import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD01
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.OrbitQuotient
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbCharts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesOpen
import Mathlib.RingTheory.Flat.LocallyFree

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo GeoVolumeTwo.Hilb
open GeoVolumeTwo.Orbit
universe u v
noncomputable section
namespace GeoVolumeTwo.OrbitQuotient
set_option backward.isDefEq.respectTransparency false
section
variable {X Y S : Scheme.{u}} {d : ℕ}

lemma degreeSurj {p : X ⟶ S} (hp : Degree p d) (hd : 0 < d) : Surjective p := by
  obtain ⟨hf, ht, hl, hr⟩ := hp
  apply p.one_le_finrank_iff_surjective.mp
  intro x
  rw [hr]
  exact hd

lemma chartIso {R M N : CommRingCat.{u}} (a : R ⟶ M) (b : R ⟶ N) (f : M ⟶ N)
    (e : a ≫ f = b) (ha : ChartRank a d) (hb : ChartRank b d)
    (hs : Function.Surjective f) : IsIso f := by
  let := a.hom.toAlgebra
  let := b.hom.toAlgebra
  obtain ⟨hp, hf, hr⟩ := ha
  obtain ⟨hp', hf', hr'⟩ := hb
  let g : M →ₗ[R] N := {
    toFun := f
    map_add' := map_add f.hom
    map_smul' := by
      intro r m
      change f.hom (a.hom r * m) = b.hom r * f.hom m
      rw [map_mul]
      exact congrArg (· * f.hom m) (ConcreteCategory.congr_hom e r) }
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact Module.bijective_of_surjective_of_rankAtStalk_eq (φ := g) hs
    fun m _ => (hr _).trans (hr' _).symm

lemma affineIso [IsAffine S] (f : X ⟶ Y) [IsClosedImmersion f] (p : Y ⟶ S)
    (h : Degree p d) (h' : Degree (f ≫ p) d) : IsIso f := by
  have := h.1
  have := h'.1
  have : IsAffine Y := isAffine_of_isAffineHom p
  obtain ⟨hx,hs⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine f
  exact (HasAffineProperty.iff_of_isAffine (P := MorphismProperty.isomorphisms Scheme)).mpr
    ⟨hx, chartIso p.appTop (f ≫ p).appTop f.appTop (Scheme.Hom.comp_appTop _ _).symm
      ((HilbFunctor.affineLocal p d).mp h) ((HilbFunctor.affineLocal _ d).mp h') hs⟩

lemma equalRankIso (f : X ⟶ Y) [IsClosedImmersion f] (p : Y ⟶ S)
    (h : Degree p d) (h' : Degree (f ≫ p) d) : IsIso f := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme)
    (S.affineCover.pullback₁ p)).mpr
  intro i
  let j := S.affineCover.f i
  have sq := IsPullback.of_hasPullback p j
  have big := (IsPullback.of_hasPullback f (pullback.fst p j)).paste_vert sq
  exact affineIso (pullback.snd f (pullback.fst p j)) (pullback.snd p j) (HilbFunctor.pullDegree sq h)
    (HilbFunctor.pullDegree big h')
end
open MonoidalCategory CartesianMonoidalCategory
open MonObj GrpObj
variable {B : Scheme.{u}} {A K T U V : Over B} {d : ℕ}
abbrev pair (x : V ⟶ A) (t : V ⟶ T) : V.left ⟶ space A T :=
  pullback.lift x.left t.left (by rw [Over.w, Over.w])

lemma pre {I : Family A d T} {t : V ⟶ T} {x : V ⟶ A} (h : Contains I t x)
    (g : U ⟶ V) : Contains I (g ≫ t) (g ≫ x) := by
  obtain ⟨e, he⟩ := h
  refine ⟨g.left ≫ e, ?_⟩
  rw [Category.assoc, he]
  apply pullback.hom_ext <;> simp

lemma restrictMem (I : Family A d T) (J : Family A d U) (f : U ⟶ T)
    (hj : J.val = inverseIdeal A f I.val) (t : V ⟶ U) (x : V ⟶ A) :
    Contains J t x ↔ Contains I (t ≫ f) x := by
  obtain ⟨a,sq⟩ := HilbFunctor.kerSquare I.val.subschemeι (change A f)
  change IsPullback a (inverseIdeal A f I.val).subschemeι _ _ at sq
  have eq : pair x t ≫ change A f = pair x (t ≫ f) := by
    apply pullback.hom_ext <;> simp [pair,change,proj]
  unfold Contains
  rw [hj]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b ≫ a, by rw [Category.assoc, sq.w, ← Category.assoc, hb]; exact eq⟩
  · rintro ⟨b,hb⟩
    exact ⟨sq.lift b (pair x t) (hb.trans eq.symm), sq.lift_snd _ _ _⟩

variable [GrpObj A] (i : K ⟶ A)
def act (x : T ⟶ A) : K ⊗ T ⟶ A := (fst K T ≫ i) * (snd K T ≫ x)
def graph (x : T ⟶ A) := pair (act i x) (snd K T)

lemma graphMono [IsClosedImmersion i.left] (x : T ⟶ A) : Mono (graph i x) := by
  let g := lift (act i x) (snd K T)
  have : Mono i := Over.mono_of_mono_left i
  have : Mono g := by
    constructor
    intro W a b e
    have es := congrArg (fun z => z ≫ snd A T) e
    have ef := congrArg (fun z => z ≫ fst A T) e
    simp only [g, Category.assoc, lift_snd] at es
    simp only [g, Category.assoc, lift_fst, act, MonObj.comp_mul] at ef
    rw [← Category.assoc a (snd K T), es, Category.assoc] at ef
    apply CartesianMonoidalCategory.hom_ext _ _ _ es
    rw [← cancel_mono i, Category.assoc, Category.assoc]
    exact mul_right_cancel ef
  exact Over.mono_left_of_mono g

lemma graphDegree (x : T ⟶ A) (hk : Degree K.hom d) :
    Degree (graph i x ≫ proj A T) d := by
  unfold graph pair proj
  rw [pullback.lift_snd]
  exact HilbFunctor.pullDegree (.of_hasPullback K.hom T.hom) hk

lemma graphClosed [IsClosedImmersion i.left] [IsSeparated A.hom] (x : T ⟶ A)
    (hk : Degree K.hom d) : IsClosedImmersion (graph i x) := by
  have := (graphDegree i x hk).1
  exact (IsClosedImmersion.iff_isFinite_and_mono _).mpr
    ⟨IsFinite.of_comp _ (proj A T), graphMono i x⟩

/-- A section of a stable family identifies it with the translated subgroup. -/
lemma orbitEq [IsClosedImmersion i.left] (hk : Degree K.hom d)
    (I : Family A d T) (s : Stable i I) (x : T ⟶ A) (hx : Contains I (𝟙 T) x) :
    ∃ a : (K ⊗ T).left ⟶ I.val.subscheme, IsIso a ∧ a ≫ I.val.subschemeι = graph i x := by
  have hm := pre hx (snd K T)
  rw [Category.comp_id] at hm
  obtain ⟨a,ha⟩ := s _ _ hm (fst K T)
  change a ≫ I.val.subschemeι = graph i x at ha
  have h : Degree (a ≫ I.val.subschemeι ≫ proj A T) d := by
    rw [← Category.assoc, ha]
    exact graphDegree i x hk
  have := h.1
  have := I.property.1
  have : Mono (a ≫ I.val.subschemeι) := ha.symm ▸ graphMono i x
  have : IsClosedImmersion a := (IsClosedImmersion.iff_isFinite_and_mono _).mpr
    ⟨IsFinite.of_comp _ (I.val.subschemeι ≫ proj A T), mono_of_mono a I.val.subschemeι⟩
  exact ⟨a, equalRankIso a _ I.property h, ha⟩

lemma graphMem (x : T ⟶ A) (t : V ⟶ T) (y : V ⟶ A) :
    (∃ b : V.left ⟶ (K ⊗ T).left, b ≫ graph i x = pair y t) ↔
    ∃ h : V ⟶ K, (h ≫ i) * (t ≫ x) = y := by
  constructor
  · rintro ⟨b,hb⟩
    have ht := congrArg (fun z => z ≫ proj A T) hb
    have hy := congrArg (fun z => z ≫ pullback.fst A.hom T.hom) hb
    simp only [graph, pair, proj, Category.assoc, pullback.lift_snd, pullback.lift_fst] at ht hy
    let c : V ⟶ K ⊗ T := Over.homMk b (by
      rw [← Over.w (snd K T), ← Category.assoc, ht, Over.w])
    have e : c ≫ snd K T = t := (Over.forget B).map_injective ht
    have e' : c ≫ act i x = y := (Over.forget B).map_injective hy
    refine ⟨c ≫ fst K T, ?_⟩
    simpa only [act, comp_mul, ← Category.assoc, e] using e'
  · rintro ⟨h,rfl⟩
    have e : lift h t ≫ act i x = (h ≫ i) * (t ≫ x) := by simp [act, comp_mul]
    refine ⟨(lift h t).left, ?_⟩
    apply pullback.hom_ext
    · simp only [graph,pair,Category.assoc,pullback.lift_fst]
      exact congrArg (fun z : V ⟶ A => z.left) e
    · simp only [graph,pair,Category.assoc,pullback.lift_snd]
      exact congrArg (fun z : V ⟶ T => z.left) (lift_snd h t)

lemma stablePull {I : Family A d T} (s : Stable i I) {J : Family A d U} (f : U ⟶ T)
    (h : J.val = inverseIdeal A f I.val) : Stable i J := by
  intro V t x hx a
  rw [restrictMem I J f h] at hx ⊢
  exact s _ _ hx a

theorem stableTorsor : Specs.GeoVolumeTwo.OrbitQuotient.stableTorsor.{u} := by
  intro k _ A K _ _ i _ _ _ d hd hk T I s
  refine ⟨degreeSurj I.property hd, s, ?_⟩
  intro V t x y hx hy
  let J : Family A d V := ⟨_, (HilbFunctor.laws A d).stable t I⟩
  have mem (z : V ⟶ A) : Contains J (𝟙 V) z ↔ Contains I t z := by
    rw [restrictMem I J t rfl, Category.id_comp]
  obtain ⟨a,ha,e⟩ := orbitEq i hk J (stablePull i s t rfl) x ((mem x).mpr hx)
  obtain ⟨b,hb⟩ := (mem y).mpr hy
  obtain ⟨h,hh⟩ := (graphMem i x (𝟙 V) y).mp ⟨b ≫ inv a, by
    rw [← e, Category.assoc, IsIso.inv_hom_id_assoc]; exact hb⟩
  rw [Category.id_comp] at hh
  have : Mono i := Over.mono_of_mono_left i
  exact ⟨h,hh,fun z hz => (cancel_mono i).mp (mul_right_cancel (hz.trans hh.symm))⟩

section
variable (I : Family A d T)
abbrev total : Over B := Over.mk (I.val.subschemeι ≫ proj A T ≫ T.hom)
abbrev base : total I ⟶ T := Over.homMk (I.val.subschemeι ≫ proj A T) (Category.assoc _ _ _)
abbrev point : total I ⟶ A := Over.homMk (I.val.subschemeι ≫ pullback.fst A.hom T.hom)
  (by rw [Category.assoc, pullback.condition]; rfl)

omit [GrpObj A] in
lemma genericMem : Contains I (base I) (point I) := by
  refine ⟨𝟙 _, ?_⟩
  apply pullback.hom_ext <;> simp [base,point,proj]

omit [GrpObj A] in
lemma memLift (t : V ⟶ T) (x : V ⟶ A) (h : Contains I t x) :
    ∃ e : V ⟶ total I, e ≫ base I = t ∧ e ≫ point I = x := by
  obtain ⟨b,hb⟩ := h
  let e : V ⟶ total I := Over.homMk b (by
    change b ≫ I.val.subschemeι ≫ proj A T ≫ T.hom = _
    rw [← Category.assoc, hb, pullback.lift_snd_assoc, Over.w])
  refine ⟨e, (Over.forget B).map_injective ?_, (Over.forget B).map_injective ?_⟩
  · change b ≫ I.val.subschemeι ≫ proj A T = _
    rw [← Category.assoc, hb, pullback.lift_snd]; rfl
  · change b ≫ I.val.subschemeι ≫ pullback.fst A.hom T.hom = _
    rw [← Category.assoc, hb, pullback.lift_fst]; rfl

def param := snd K (total I) ≫ base I

/-- Apply the finite flat factorization locus to the universal action test. -/
lemma closedTest (hk : Degree K.hom d) :
    ∃ L : T.left.IdealSheafData, ∀ {U : Over B} (f : U ⟶ T) (J : Family A d U),
      J.val = inverseIdeal A f I.val →
      ((∃ b : U.left ⟶ L.subscheme, b ≫ L.subschemeι = f.left) ↔ Stable i J) := by
  let F := K ⊗ total I
  let p := param (K := K) I
  let y := act i (point I)
  have h : Degree (snd K (total I)).left d :=
    HilbFunctor.pullDegree (.of_hasPullback _ _) hk
  have h' : Degree (base I).left d := I.property
  obtain ⟨hf,ht,hl,_⟩ := h
  obtain ⟨hf',ht',hl',_⟩ := h'
  have : IsFinite p.left := inferInstanceAs (IsFinite ((snd K (total I)).left ≫ (base I).left))
  have : Flat p.left := inferInstanceAs (Flat ((snd K (total I)).left ≫ (base I).left))
  have : LocallyOfFinitePresentation p.left := inferInstanceAs
    (LocallyOfFinitePresentation ((snd K (total I)).left ≫ (base I).left))
  obtain ⟨L,hL⟩ := HilbClosed.factorization p.left (pair y p) I.val.subschemeι
  refine ⟨L, ?_⟩
  intro U f J hj
  rw [hL]
  constructor
  · rintro ⟨c,hc⟩ V t x hx a
    rw [restrictMem I J f hj] at hx ⊢
    obtain ⟨e,he,hx'⟩ := memLift I _ _ hx
    let z := lift a e
    have hz : z ≫ p = t ≫ f := by simp [z,p,param,he]
    have hy : z ≫ y = (a ≫ i) * x := by simp [z,y,act,comp_mul,hx']
    let w := pullback.lift z.left t.left (congrArg (fun g : V ⟶ T => g.left) hz :
      z.left ≫ p.left = t.left ≫ f.left)
    refine ⟨w ≫ c, ?_⟩
    rw [Category.assoc,hc,← Category.assoc, pullback.lift_fst]
    apply pullback.hom_ext
    · simp only [pair,Category.assoc,pullback.lift_fst]
      exact congrArg (fun g : V ⟶ A => g.left) hy
    · simp only [pair,Category.assoc,pullback.lift_snd]
      exact congrArg (fun g : V ⟶ T => g.left) hz
  · intro s
    let W := Over.mk (pullback.snd p.left f.left ≫ U.hom)
    let t : W ⟶ U := Over.homMk (pullback.snd p.left f.left) rfl
    let z : W ⟶ F := Over.homMk (pullback.fst p.left f.left) (by
      rw [← Over.w p, ← Category.assoc, pullback.condition, Category.assoc, Over.w]; rfl)
    have hz : z ≫ p = t ≫ f := (Over.forget B).map_injective pullback.condition
    have hm := pre (genericMem I) (z ≫ snd K (total I))
    rw [Category.assoc] at hm
    change Contains I (z ≫ p) _ at hm
    rw [hz] at hm
    have hs := s t _ ((restrictMem I J f hj t _).mpr hm) (z ≫ fst K (total I))
    rw [restrictMem I J f hj, ← hz] at hs
    have hy : z ≫ y = ((z ≫ fst K (total I)) ≫ i) * ((z ≫ snd K (total I)) ≫ point I) := by
      simp [y,act,comp_mul]
    rw [← hy] at hs
    obtain ⟨c,hc⟩ := hs
    refine ⟨c, ?_⟩
    rw [hc]
    apply pullback.hom_ext <;> simp [pair,z]
end

variable {H D : Over B} {L : Laws A d} (r : (presheaf A d L).RepresentableBy H)
abbrev fam (t : T ⟶ H) : Family A d T := r.homEquiv t

omit [GrpObj A] in
lemma natural (t : T ⟶ H) (f : U ⟶ T) :
    (fam r (f ≫ t)).val = inverseIdeal A f (fam r t).val :=
  congrArg (fun I : Family A d U => I.val) (r.homEquiv_comp f t)

lemma locus (hk : Degree K.hom d) :
    ∃ (D : Over B) (j : D ⟶ H), ClosedLocus i r j := by
  obtain ⟨J,hJ⟩ := closedTest i (fam r (𝟙 H)) hk
  let D := Over.mk (J.subschemeι ≫ H.hom)
  let j : D ⟶ H := Over.homMk J.subschemeι rfl
  refine ⟨D,j,inferInstanceAs (IsClosedImmersion J.subschemeι),?_⟩
  intro V f
  rw [← hJ f _ (HilbFunctor.classifies A d L H r V f)]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨Over.homMk b (by change b ≫ J.subschemeι ≫ H.hom = _
                            rw [← Category.assoc,hb,Over.w]), (Over.forget B).map_injective hb⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b.left,rfl⟩

lemma classifyStable {j : D ⟶ H} (c : ClosedLocus i r j) (I : Family A d T) :
    Stable i I ↔ ∃ b : T ⟶ D, fam r (b ≫ j) = I := by
  obtain ⟨f,rfl⟩ := r.homEquiv.surjective I
  rw [c.2 T f]
  exact exists_congr fun b => r.homEquiv.injective.eq_iff.symm

lemma glue {Idx : Type v} {X : Idx → Over B} (f : ∀ a, X a ⟶ T)
    (hf : Presieve.ofArrows (fun a => (X a).left) (fun a => (f a).left)
      ∈ Scheme.fppfPrecoverage T.left) (g : ∀ a, X a ⟶ D)
    (hg : ∀ a b (V : Over B) (l : V ⟶ X a) (m : V ⟶ X b),
      l ≫ f a = m ≫ f b → l ≫ g a = m ≫ g b) :
    ∃! t : T ⟶ D, ∀ a, f a ≫ t = g a := by
  have ov (a b : Idx) : pullback.fst (f a).left (f b).left ≫ (g a).left =
      pullback.snd (f a).left (f b).left ≫ (g b).left := by
    let W := Over.mk (pullback.snd (f a).left (f b).left ≫ (X b).hom)
    let l : W ⟶ X a := Over.homMk (pullback.fst (f a).left (f b).left) (by
      rw [← Over.w (f a), ← Category.assoc, pullback.condition, Category.assoc, Over.w]; rfl)
    let m : W ⟶ X b := Over.homMk (pullback.snd (f a).left (f b).left) rfl
    exact congrArg (fun z : W ⟶ D => z.left)
      (hg a b W l m ((Over.forget B).map_injective pullback.condition))
  obtain ⟨t,⟨ht,he⟩,hu⟩ := DesOpen.fppfMapsOver _ hf T.hom D.hom (fun a => (g a).left)
    (fun a => by rw [Over.w,Over.w]) ov
  refine ⟨Over.homMk t ht,fun a => (Over.forget B).map_injective (he a),?_⟩
  intro z hz
  exact (Over.forget B).map_injective (hu z.left ⟨Over.w _,fun a =>
    congrArg (fun w : X a ⟶ D => w.left) (hz a)⟩)

theorem descent : Specs.GeoVolumeTwo.OrbitQuotient.descent.{u,v} := by
  intro k _ A K _ _ i _ _ ha d hd hk Idx T U f hf I s h
  obtain ⟨H,_,_,_,_,r,_⟩ := HilbCharts.represents A (MOD01.structureTheorem A ha).2.2 d
    (HilbFunctor.laws A d)
  obtain ⟨D,j,c⟩ := locus i r hk
  have := c.1
  have : Mono j := Over.mono_of_mono_left j
  choose g hg using fun a => (classifyStable i r c (I a)).mp (s a)
  have comp (a b : Idx) (V : SchemeOverRing k) (l : V ⟶ U a) (m : V ⟶ U b)
      (e : l ≫ f a = m ≫ f b) : l ≫ g a = m ≫ g b := by
    rw [← cancel_mono j, Category.assoc, Category.assoc]
    apply r.homEquiv.injective
    apply Subtype.ext
    rw [natural r _ l, natural r _ m, hg, hg]
    exact h a b V l m e
  obtain ⟨t,ht,hu⟩ := glue f hf g comp
  refine ⟨fam r (t ≫ j), ⟨(classifyStable i r c _).mpr ⟨t,rfl⟩,?_⟩,?_⟩
  · intro a
    rw [← natural, ← Category.assoc, ht, hg]
  · rintro J ⟨sj,hj⟩
    obtain ⟨w,rfl⟩ := (classifyStable i r c J).mp sj
    suffices w = t by rw [this]
    apply hu
    intro a
    rw [← cancel_mono j, Category.assoc]
    apply r.homEquiv.injective
    apply Subtype.ext
    change (fam r (f a ≫ w ≫ j)).val = (fam r (g a ≫ j)).val
    rw [natural, hg]
    exact hj a

lemma existsTranslate [GrpObj K] [IsMonHom i] [IsClosedImmersion i.left] [IsSeparated A.hom]
    (hk : Degree K.hom d) (x : T ⟶ A) : ∃ I : Family A d T, Stable i I ∧ Contains I (𝟙 T) x := by
  let g := graph i x
  have : IsClosedImmersion g := graphClosed i x hk
  have eq : inv g.toImage ≫ g = g.ker.subschemeι := by
    rw [← cancel_epi g.toImage, IsIso.hom_inv_id_assoc]
    exact g.toImage_imageι.symm
  have deg : Degree (g.ker.subschemeι ≫ proj A T) d := by
    rw [← eq, Category.assoc]
    have sq : IsPullback (inv g.toImage) (inv g.toImage ≫ g ≫ proj A T)
        (g ≫ proj A T) (𝟙 _) := IsPullback.of_horiz_isIso (by simp)
    exact HilbFunctor.pullDegree sq (graphDegree i x hk)
  let I : Family A d T := ⟨g.ker,deg⟩
  have mem (V : Over B) (t : V ⟶ T) (y : V ⟶ A) : Contains I t y ↔
      ∃ h : V ⟶ K, (h ≫ i) * (t ≫ x) = y := by
    rw [← graphMem]
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b ≫ inv g.toImage, by rw [Category.assoc]; change b ≫ inv g.toImage ≫ g = _
                                   rw [eq]; exact hb⟩
    · rintro ⟨b,hb⟩
      exact ⟨b ≫ g.toImage, by
        change (b ≫ g.toImage) ≫ g.imageι = _
        rw [Category.assoc,g.toImage_imageι]; exact hb⟩
  refine ⟨I,?_,(mem _ _ _).mpr ⟨1,by simp⟩⟩
  intro V t y hy h
  obtain ⟨a,rfl⟩ := (mem _ _ _).mp hy
  exact (mem _ _ _).mpr ⟨h * a,by rw [mul_comp,_root_.mul_assoc]⟩

lemma pointedUnique [IsClosedImmersion i.left] (hk : Degree K.hom d) (I J : Family A d T)
    (si : Stable i I) (sj : Stable i J) (x : T ⟶ A)
    (hi : Contains I (𝟙 T) x) (hj : Contains J (𝟙 T) x) : I = J := by
  obtain ⟨a,ha,ea⟩ := orbitEq i hk I si x hi
  obtain ⟨b,hb,eb⟩ := orbitEq i hk J sj x hj
  apply Subtype.ext
  rw [← I.val.ker_subschemeι, ← J.val.ker_subschemeι, ← Scheme.Hom.ker_comp_of_isIso a,
    ← Scheme.Hom.ker_comp_of_isIso b J.val.subschemeι, ea, eb]

omit [GrpObj A] in
lemma incidenceDegree {q : A ⟶ D} (I : Family A d D)
    (h : ∀ (V : Over B) (t : V ⟶ D) (x : V ⟶ A), Contains I t x ↔ x ≫ q = t) :
    Degree q.left d := by
  obtain ⟨a,ha,he⟩ := memLift I q (𝟙 A) ((h _ _ _).mpr (Category.id_comp _))
  have eq := (h _ _ _).mp (genericMem I)
  have ea : point I ≫ a = 𝟙 _ := by
    apply (Over.forget B).map_injective
    apply (cancel_mono I.val.subschemeι).mp
    apply pullback.hom_ext
    · exact congrArg (fun z : total I ⟶ A => z.left) (show (point I ≫ a) ≫ point I =
        𝟙 _ ≫ point I by rw [Category.assoc,he,Category.comp_id,Category.id_comp])
    · exact congrArg (fun z : total I ⟶ D => z.left) (show (point I ≫ a) ≫ base I =
        𝟙 _ ≫ base I by rw [Category.assoc,ha,eq,Category.id_comp])
  have : IsIso a := ⟨⟨point I,he,ea⟩⟩
  have : IsIso a.left := (Over.forget B).map_isIso a
  have sq : IsPullback a.left q.left (base I).left (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact congrArg (fun z : A ⟶ D => z.left) ha⟩
  exact HilbFunctor.pullDegree sq I.property

lemma universalMap [GrpObj K] [IsMonHom i] [IsClosedImmersion i.left] [IsSeparated A.hom]
    (hd : 0 < d) (hk : Degree K.hom d) {j : D ⟶ H} (c : ClosedLocus i r j) :
    ∃ q : A ⟶ D, Universal i r j q := by
  obtain ⟨I,s,hx⟩ := existsTranslate i hk (𝟙 A)
  obtain ⟨q,rfl⟩ := (classifyStable i r c I).mp s
  have := c.1
  have : Mono j := Over.mono_of_mono_left j
  have st : Stable i (fam r j) := (c.2 D j).mpr ⟨𝟙 _,Category.id_comp _⟩
  have mem (V : Over B) (t : V ⟶ D) (x : V ⟶ A) :
      Contains (fam r j) t x ↔ x ≫ q = t := by
    have ht := restrictMem (fam r j) (fam r (t ≫ j)) t (natural r j t) (𝟙 V) x
    rw [Category.id_comp] at ht
    have hq := pre hx x
    simp only [Category.comp_id] at hq
    have e := restrictMem (fam r (q ≫ j)) (fam r (x ≫ q ≫ j)) x
      (natural r _ _) (𝟙 V) x
    rw [Category.id_comp] at e
    constructor
    · intro h
      rw [← cancel_mono j,Category.assoc]
      apply r.homEquiv.injective
      exact pointedUnique i hk _ _ (stablePull i s x (natural r _ _))
        (stablePull i st t (natural r _ _)) x (e.mpr hq) (ht.mpr h)
    · rintro rfl
      apply ht.mp
      rw [Category.assoc]
      exact e.mpr hq
  have deg := incidenceDegree (fam r j) mem
  refine ⟨q,deg,degreeSurj deg hd,mem,?_⟩
  intro V x y
  have hm := (mem V (x ≫ q) x).mpr rfl
  constructor
  · intro e
    let J := fam r ((x ≫ q) ≫ j)
    have hj := stablePull i st (x ≫ q) (J := J) (natural r _ _)
    have a (z : V ⟶ A) : Contains J (𝟙 V) z ↔ z ≫ q = x ≫ q := by
      rw [restrictMem (fam r j) J (x ≫ q) (natural r _ _),Category.id_comp,mem]
    obtain ⟨b,hb,eb⟩ := orbitEq i hk J hj x ((a x).mpr rfl)
    obtain ⟨w,hw⟩ := (a y).mpr e.symm
    have z := (graphMem i x (𝟙 V) y).mp ⟨w ≫ inv b,by
      rw [← eb,Category.assoc,IsIso.inv_hom_id_assoc]; exact hw⟩
    rwa [Category.id_comp] at z
  · rintro ⟨a,rfl⟩
    exact ((mem _ _ _).mp (st _ _ hm a)).symm

def Cover (f : U ⟶ V) : Prop :=
  Flat f.left ∧ Surjective f.left ∧ LocallyOfFinitePresentation f.left

lemma coverBase {X Y W Z : Scheme.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) (h : Flat f ∧ Surjective f ∧ LocallyOfFinitePresentation f) :
    Flat b ∧ Surjective b ∧ LocallyOfFinitePresentation b :=
  ⟨MorphismProperty.of_isPullback (P := @Flat) sq h.1,
   MorphismProperty.of_isPullback (P := @Surjective) sq h.2.1,
   MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq h.2.2⟩

lemma tensorCover {f : T ⟶ U} {g : V ⟶ D} (hf : Cover f) (hg : Cover g) :
    Cover (f ⊗ₘ g) := by
  have s : IsPullback (fst T V).left (f ▷ V).left f.left (fst U V).left := by
    apply IsPullback.flip
    apply IsPullback.of_right _ _ (IsPullback.of_hasPullback U.hom V.hom).flip
    · simp
      exact (IsPullback.of_hasPullback _ _).flip
    · simp
  have t : IsPullback (snd U V).left (U ◁ g).left g.left (snd U D).left := by
    apply IsPullback.flip
    apply IsPullback.of_right _ _ (IsPullback.of_hasPullback U.hom D.hom)
    · simp
      exact IsPullback.of_hasPullback _ _
    · simp
  obtain ⟨a,b,c⟩ := coverBase s hf
  obtain ⟨a',b',c'⟩ := coverBase t hg
  rw [tensorHom_def]
  unfold Cover
  rw [Over.comp_left]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

lemma descendMap {f : T ⟶ U} (hf : Cover f) (g : T ⟶ D)
    (h : ∀ (V : Over B) (a b : V ⟶ T), a ≫ f = b ≫ f → a ≫ g = b ≫ g) :
    ∃! z : U ⟶ D, f ≫ z = g := by
  obtain ⟨a,b,c⟩ := hf
  have cov : Presieve.ofArrows (fun _ : PUnit.{1} => T.left) (fun _ => f.left)
      ∈ Scheme.fppfPrecoverage U.left := by
    rw [Presieve.ofArrows_pUnit]
    exact f.left.singleton_mem_fppfPrecoverage
  obtain ⟨z,hz,hu⟩ := glue (X := fun _ : PUnit.{1} => T) (fun _ => f) cov
    (fun _ => g) (fun _ _ => h)
  exact ⟨z,hz .unit,fun w hw => hu w (fun _ => hw)⟩

lemma coverEpi {f : T ⟶ U} (hf : Cover f) : Epi f := by
  constructor
  intro D a b e
  exact (descendMap hf (f ≫ b) (by intros; simp_all only [← Category.assoc])).unique e rfl
open scoped CategoryTheory.Obj
lemma groupDescent [GrpObj K] [IsMonHom i] [IsCommMonObj A]
    (q : A ⟶ D) (cov : Cover q)
    (rel : ∀ (V : Over B) (x y : V ⟶ A), x ≫ q = y ≫ q ↔ ∃ h : V ⟶ K, (h ≫ i) * x = y) :
    ∃ _ : GrpObj D, IsCommMonObj D ∧ IsMonHom q := by
  have cm := tensorCover cov cov
  have : Epi q := coverEpi cov
  have : Epi (q ⊗ₘ q) := coverEpi cm
  have : Epi ((q ⊗ₘ q) ⊗ₘ q) := coverEpi (tensorCover cm cov)
  have mi (V : Over B) (x y : V ⟶ A) (h : x ≫ q = y ≫ q) :
      x ≫ ι[A] ≫ q = y ≫ ι[A] ≫ q := by
    change x⁻¹ ≫ q = y⁻¹ ≫ q
    obtain ⟨a,rfl⟩ := (rel _ _ _).mp h
    exact (rel _ _ _).mpr ⟨a⁻¹,by rw [inv_comp,_root_.mul_inv_rev,_root_.mul_comm]⟩
  have mm (V : Over B) (x y : V ⟶ A ⊗ A) (h : x ≫ (q ⊗ₘ q) = y ≫ (q ⊗ₘ q)) :
      x ≫ μ[A] ≫ q = y ≫ μ[A] ≫ q := by
    have h₁ := congrArg (fun z => z ≫ fst D D) h
    have h₂ := congrArg (fun z => z ≫ snd D D) h
    simp only [Category.assoc,tensorHom_fst,tensorHom_snd] at h₁ h₂
    obtain ⟨a,ha⟩ := (rel V (x ≫ fst _ _) (y ≫ fst _ _)).mp (by simpa using h₁)
    obtain ⟨b,hb⟩ := (rel V (x ≫ snd _ _) (y ≫ snd _ _)).mp (by simpa using h₂)
    rw [← Category.assoc,← Category.assoc]
    apply (rel _ _ _).mpr
    refine ⟨a * b,?_⟩
    have e (z : V ⟶ A ⊗ A) : z ≫ μ[A] = (z ≫ fst A A) * (z ≫ snd A A) := by
      change _ = lift _ _ ≫ _
      simp
    rw [e x,e y,← ha,← hb,mul_comp,_root_.mul_mul_mul_comm]
  obtain ⟨m,hm,_⟩ := descendMap cm _ mm
  obtain ⟨n,hn,_⟩ := descendMap cov _ mi
  have prod (V : Over B) (a b : V ⟶ A) :
      lift (a ≫ q) (b ≫ q) ≫ m = (a * b) ≫ q := by
    rw [← lift_map, Category.assoc, hm, ← Category.assoc]
    rfl
  let e := η[A] ≫ q
  have wl {X : Over B} (z : X ⟶ A) : ((z ≫ q) ⊗ₘ q) ≫ m = z ▷ A ≫ μ[A] ≫ q := by
    simpa only [Category.id_comp, tensorHom_id,hm] using (tensorHom_comp_tensorHom_assoc z (𝟙 A) q q m).symm
  have wr {X : Over B} (z : X ⟶ A) : (q ⊗ₘ (z ≫ q)) ≫ m = A ◁ z ≫ μ[A] ≫ q := by
    simpa only [Category.id_comp,id_tensorHom,hm] using (tensorHom_comp_tensorHom_assoc (𝟙 A) z q q m).symm
  let dm : MonObj D := {
    one := e
    mul := m
    one_mul := by
      have : Epi (𝟙_ (Over B) ◁ q) := by
        rw [← id_tensorHom]
        exact coverEpi (tensorCover (f := 𝟙 _) ⟨inferInstance,inferInstance,inferInstance⟩ cov)
      rw [← cancel_epi (𝟙_ (Over B) ◁ q), leftUnitor_naturality]
      rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
      unfold e
      rw [wl, MonObj.one_mul_assoc]
    mul_one := by
      have : Epi (q ▷ 𝟙_ (Over B)) := by
        rw [← tensorHom_id]
        exact coverEpi (tensorCover cov (g := 𝟙 _) ⟨inferInstance,inferInstance,inferInstance⟩)
      rw [← cancel_epi (q ▷ 𝟙_ (Over B)),rightUnitor_naturality]
      rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
      unfold e
      rw [wr, MonObj.mul_one_assoc]
    mul_assoc := by
      rw [← cancel_epi ((q ⊗ₘ q) ⊗ₘ q), associator_naturality_assoc]
      simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        Category.comp_id, hm]
      rw [wl,wr,MonObj.mul_assoc_assoc] }
  have left : lift n (𝟙 D) ≫ m = toUnit D ≫ e := by
    rw [← cancel_epi q, ← Category.assoc, comp_lift,hn,Category.comp_id]
    simpa [e,Hom.mul_def] using prod A ι[A] (𝟙 A)
  have right : lift (𝟙 D) n ≫ m = toUnit D ≫ e := by
    rw [← cancel_epi q, ← Category.assoc, comp_lift,hn,Category.comp_id]
    simpa [e,Hom.mul_def] using prod A (𝟙 A) ι[A]
  let dg : GrpObj D := ⟨n,left,right⟩
  refine ⟨dg,⟨?_⟩,⟨rfl,hm.symm⟩⟩
  change (β_ D D).hom ≫ m = m
  rw [← cancel_epi (q ⊗ₘ q), BraidedCategory.braiding_naturality_assoc, hm,
    IsCommMonObj.mul_comm_assoc]

lemma geoImage {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) [Surjective f]
    [GeometricallyIrreducible (f ≫ g)] : GeometricallyIrreducible g := by
  constructor
  intro k _ y Z a b sq
  have big := (IsPullback.of_hasPullback f a).paste_vert sq
  have : IrreducibleSpace ↥(pullback f a) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace y _ _ big
  apply (irreducibleSpace_def _).mpr
  have h := (IrreducibleSpace.isIrreducible_univ ↥(pullback f a)).image (pullback.snd f a) (pullback.snd f a).continuous.continuousOn
  rwa [Set.image_univ,(pullback.snd f a).surjective.range_eq] at h

open private pointDim_residue_trdeg pointDim_add_fiber from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open SchemeFoundations.ChowCycleGroups TopologicalSpace

/-- Compare the dimensions of the generic point closures. The finite fibre contributes zero. -/
lemma dimImage {k : Type u} [Field k] {X Y : Scheme.{u}} [IrreducibleSpace X]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [IsFinite f] [Surjective f] :
    topologicalKrullDim Y = topologicalKrullDim X := by
  let x := genericPoint X
  have hy : IsGenericPoint (f x) (Set.univ : Set Y) := by
    simpa [Set.image_univ, f.surjective.range_eq] using (genericPoint_spec X).image f.continuous
  have h0 : pointDim (X := f.fiber (f x)) (f.asFiber x) = ((0 : ℕ) : WithBot ℕ∞) := by
    let t := f.asFiber x
    change topologicalKrullDim (closure ({t} : Set (f.fiber (f x)))) = _
    rw [isClosed_singleton.closure_eq]
    apply le_antisymm (topologicalKrullDim_zero_of_discreteTopology _)
    have : Nonempty (IrreducibleCloseds ({t} : Set (f.fiber (f x)))) :=
      ⟨{(⟨t,rfl⟩ : ↥({t} : Set (f.fiber (f x))))}⟩
    exact Order.krullDim_nonneg
  obtain ⟨n,hn,_⟩ := pointDim_residue_trdeg p (f x)
  have h := pointDim_add_fiber p f x hn h0
  change topologicalKrullDim (closure ({x} : Set X)) = _ at h
  change topologicalKrullDim (closure ({f x} : Set Y)) = _ at hn
  rw [(genericPoint_spec X).def,Nat.add_zero] at h
  rw [hy.def] at hn
  exact ((Homeomorph.Set.univ Y).isHomeomorph.topologicalKrullDim_eq _).symm.trans
    (hn.trans (h.symm.trans ((Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq _)))

theorem quotient : Specs.GeoVolumeTwo.OrbitQuotient.quotient.{u} := by
  intro k _ A K _ _ i _ _ ha d hd hk
  obtain ⟨_,comm,pr⟩ := MOD01.structureTheorem A ha
  have := ha.1
  have := ha.2
  have : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  let laws := HilbFunctor.laws A d
  obtain ⟨H,_,sep,ft,qc,r,_⟩ := HilbCharts.represents A pr d laws
  obtain ⟨D,j,c⟩ := locus i r hk
  obtain ⟨q,hq⟩ := universalMap i r hd hk c
  have := c.1
  have := hq.1.1
  have := hq.2.1
  have hD : IsSeparated D.hom := by rw [← Over.w j]; infer_instance
  have hft : LocallyOfFiniteType D.hom := by rw [← Over.w j]; infer_instance
  have hqc : QuasiCompact D.hom := by rw [← Over.w j]; infer_instance
  have : UniversallyClosed (q.left ≫ D.hom) := by rw [Over.w]; infer_instance
  have := UniversallyClosed.of_comp_surjective q.left D.hom
  have : GeometricallyIrreducible (q.left ≫ D.hom) := by rw [Over.w]; infer_instance
  exact ⟨laws,H,r,D,j,q,sep,ft,qc,c,hq,
    groupDescent i q ⟨hq.1.2.1,hq.2.1,hq.1.2.2.1⟩ hq.2.2.2,
    ⟨⟩,geoImage q.left D.hom,dimImage D.hom q.left⟩

end GeoVolumeTwo.OrbitQuotient
