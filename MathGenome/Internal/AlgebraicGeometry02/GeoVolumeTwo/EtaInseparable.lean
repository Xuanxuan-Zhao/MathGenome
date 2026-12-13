import Batteries.Tactic.OpenPrivate
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaInseparable
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA08

open CategoryTheory Limits AlgebraicGeometry Opposite DerivedCategory.Plus
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.Continuity GeoVolumeTwo.ETAA08
universe u
noncomputable section
namespace GeoVolumeTwo.EtaInseparable
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

lemma quotientIso {C : Type*} [Category* C] [Abelian C]
    {B D E B' D' E' : C} {f : B ⟶ D} {g : D ⟶ E}
    {f' : B' ⟶ D'} {g' : D' ⟶ E'} [Epi g] [Epi g']
    {w : f ≫ g = 0} {w' : f' ≫ g' = 0}
    (_h : (ShortComplex.mk f g w).Exact) (h' : (ShortComplex.mk f' g' w').Exact)
    (a : B ⟶ B') (b : D ⟶ D') (c : E ⟶ E') [IsIso a] [IsIso b]
    (s : f ≫ b = a ≫ f') (t : g ≫ c = b ≫ g') : IsIso c := by
  obtain ⟨r,hr⟩ := h'.desc' (inv b ≫ g) (by
    change f' ≫ inv b ≫ g = 0
    rw [← cancel_epi a, ← Category.assoc, ← s, Category.assoc,
      IsIso.hom_inv_id_assoc, w, comp_zero])
  change g' ≫ r = _ at hr
  refine ⟨r, ?_, ?_⟩
  · rw [← cancel_epi g, ← Category.assoc, t, Category.assoc, hr,
      IsIso.hom_inv_id_assoc, Category.comp_id]
  · rw [← cancel_epi g', ← Category.assoc, hr, Category.assoc, t,
      IsIso.inv_hom_id_assoc, Category.comp_id]

section
variable {A : Type (u+1)} [Category.{u} A] [Abelian A]
  [∀ X : Scheme.{u}, HasSheafify X.smallEtaleTopology A]
  [∀ X : Scheme.{u}, EnoughInjectives (Sh X A)]
  {X Y : Scheme.{u}} {d : continuousChange.{u}} (P : Pull A d)
  (p : Y ⟶ X) [(direct A d p).IsEquivalence]

/-- Dimension shifting for the given cohomology maps. An equivalence carries the
injective embedding and its cokernel to a second such resolution. -/
lemma comparison (G : Sh Y A) (n : ℕ) :
    IsIso (P.map (p := p) (G := G) (𝟙 _) n) := by
  induction n generalizing G with
  | zero =>
    rw [← isIso_comp_right_iff _ (Functor.whiskerLeft (change p).op ((P.zero Y).hom.app G)),
      P.base]
    change IsIso (_ ≫ 𝟙 _)
    infer_instance
  | succ n ih =>
    let R := direct A d p
    let T := resolution G
    let S := T.map R
    have t : T.ShortExact := ses G
    have s : S.ShortExact := t.map_of_exact R
    have i : Injective T.X₂ := inferInstanceAs (Injective (Injective.under G))
    have j : Injective S.X₂ := R.injective_obj T.X₂
    have := boundary_epi s n (positive (inclusion A X) S.X₂ n)
    have := boundary_epi t n (positive (inclusion A Y) T.X₂ n)
    obtain ⟨w,h⟩ := boundary_exact s n
    obtain ⟨v,k⟩ := boundary_exact t n
    have h₂ := ih T.X₂
    have h₃ := ih T.X₃
    exact quotientIso h (k.map (pre A p))
      (P.map (p := p) (G := T.X₂) (𝟙 _) n)
      (P.map (p := p) (G := T.X₃) (𝟙 _) n)
      (P.map (p := p) (G := G) (𝟙 _) (n+1))
      (P.natural _ _ S.g T.g (by exact (Category.comp_id S.g).trans (Category.id_comp S.g).symm) n)
      (P.delta s t (𝟙 S) n)

lemma restriction [HasColimitsOfSize.{u,u} A] (a : Adjoints A d)
    (F : Sh X A) (U : X.Etale) {V : Y.Etale} (e : V ⟶ (change p).obj U) [IsIso e]
    (n : ℕ) : IsIso (along P ((a p).unit.app F) U e n) := by
  have := (a p).isEquivalence_left_of_isEquivalence_right
  let G := (inverseImage A p).obj F
  let b := (a p).unit.app F
  have eq := P.natural b (𝟙 _) b (𝟙 G) (by erw [(direct A d p).map_id, Category.comp_id]) n
  erw [(classes A Y n).map_id, Functor.whiskerLeft_id, Category.comp_id] at eq
  have := comparison P p G n
  have : IsIso (P.map b n) := by rw [← eq]; infer_instance
  unfold along
  infer_instance
end

lemma directEquivalence (d : continuousChange.{u}) {X Y : Scheme.{u}} (p : Y ⟶ X)
    (q : X ⟶ Y) (a : change (q ≫ p) ≅ 𝟭 _) (b : change (p ≫ q) ≅ 𝟭 _) :
    (direct AddCommGrpCat.{u} d p).IsEquivalence := by
  have := d (q ≫ p)
  have := d (p ≫ q)
  exact (CategoryTheory.Equivalence.mk (direct AddCommGrpCat.{u} d p) (direct AddCommGrpCat.{u} d q)
    ((directComp _ d p q _ rfl) ≪≫ Functor.sheafPushforwardContinuousId' b _ _).symm
    ((directComp _ d q p _ rfl) ≪≫ Functor.sheafPushforwardContinuousId' a _ _)).isEquivalence_functor

/-- A reverse map on the ground schemes lifts through the cartesian square.
The two composites are determined by their projections. -/
lemma reverseProjection {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) (r : S ⟶ T)
    (x : X ⟶ X) (y : pullback f g ⟶ pullback f g)
    (hx : x ≫ f = f ≫ r ≫ g)
    (h₁ : y ≫ pullback.fst f g = pullback.fst f g ≫ x)
    (h₂ : y ≫ pullback.snd f g = pullback.snd f g ≫ g ≫ r) :
    ∃ q : X ⟶ pullback f g, q ≫ pullback.fst f g = x ∧ pullback.fst f g ≫ q = y := by
  refine ⟨pullback.lift x (f ≫ r) (by rw [Category.assoc, hx]), by simp, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, h₁]
  · rw [Category.assoc, pullback.lift_snd, h₂, pullback.condition_assoc]

lemma groundReverse (k K : Type u) [Field k] [Field K] [Algebra k K]
    [IsPurelyInseparable.HasExponent k K] (p : ℕ) [ExpChar k p] [ExpChar K p] :
    let n := IsPurelyInseparable.exponent k K
    let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
    ∃ r : Spec (.of k) ⟶ Spec (.of K),
      r ≫ g = Spec.map (CommRingCat.ofHom (iterateFrobenius k p n)) ∧
      g ≫ r = Spec.map (CommRingCat.ofHom (iterateFrobenius K p n)) := by
  intro n g
  refine ⟨Spec.map (CommRingCat.ofHom
    (IsPurelyInseparable.iterateFrobenius k K p (n := n) le_rfl)), ?_, ?_⟩
  · unfold g
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact IsPurelyInseparable.iterateFrobenius_algebraMap K p le_rfl a
  · unfold g
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact IsPurelyInseparable.algebraMap_iterateFrobenius k p le_rfl a

/-- The relative map is étale and universally injective, so its diagonal is a
surjective open immersion. The map itself is then both mono and an effective epi. -/
lemma relativeIso {X U : Scheme.{u}} (f : U ⟶ X) [AlgebraicGeometry.Etale f]
    (x : X ⟶ X) (u : U ⟶ U) [UniversallyInjective x] [UniversallyInjective u]
    [Surjective u] (w : u ≫ f = f ≫ x) :
    IsIso (pullback.lift u f w) := by
  let l := pullback.lift u f w
  have h : l ≫ pullback.fst f x = u := pullback.lift_fst _ _ _
  have e : AlgebraicGeometry.Etale l := by
    have : AlgebraicGeometry.Etale (l ≫ pullback.snd f x) := by
      rw [show l ≫ pullback.snd f x = f from pullback.lift_snd _ _ _]
      infer_instance
    exact AlgebraicGeometry.Etale.of_comp l (pullback.snd f x)
  have i : UniversallyInjective l := by
    apply (tfae_universallyInjective l).out 1 2 |>.mpr
    intro K _ a b hab
    have eqv := (tfae_universallyInjective u).out 1 2
    have inj := eqv.mp ‹UniversallyInjective u› K
    apply inj
    change a ≫ l = b ≫ l at hab
    change a ≫ u = b ≫ u
    rw [← h, ← Category.assoc, hab, Category.assoc]
  have : Mono l := by
    apply (pullback.isIso_diagonal_iff l).mp
    exact (isIso_iff_isOpenImmersion_and_surjective _).mpr
      ⟨inferInstance, (UniversallyInjective.iff_diagonal l).mp i⟩
  have : Surjective l := by
    rw [surjective_iff]
    intro z
    obtain ⟨t,ht⟩ := u.surjective (pullback.fst f x z)
    have : UniversallyInjective (pullback.fst f x) := MorphismProperty.pullback_fst (P := @UniversallyInjective) _ _ ‹_›
    refine ⟨t, (pullback.fst f x).injective ?_⟩
    rw [← Scheme.Hom.comp_apply, h, ht]
  exact isIso_of_mono_of_strongEpi l

variable {k : Type u} [Field k] (p : ℕ) [ExpChar k p] (n : ℕ)
  {X Y : Scheme.{u}} {R S : CommRingCat.{u}}

def powerRing (a : Spec R ⟶ Spec (.of k)) : R ⟶ R :=
  CommRingCat.ofHom {
    toFun := fun x => x ^ p ^ n
    map_one' := one_pow _
    map_mul' := fun x y => mul_pow x y _
    map_zero' := zero_pow (expChar_pow_pos k p n).ne'
    map_add' := by
      intro x y
      nontriviality R
      have := expChar_of_injective_ringHom (Spec.preimage a).hom.injective p
      exact add_pow_expChar_pow .. }

abbrev powerSpec (a : Spec R ⟶ Spec (.of k)) := Spec.map (powerRing p n a)

lemma powerNat (a : Spec R ⟶ Spec (.of k)) (b : Spec S ⟶ Spec (.of k))
    (f : Spec R ⟶ Spec S) : f ≫ powerSpec p n b = powerSpec p n a ≫ f := by
  rw [← Spec.map_preimage f, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  exact map_pow (Spec.preimage f).hom x (p ^ n)

/-- Glue the power maps on an affine cover. The formula on every affine test
scheme makes the construction independent of the charts. -/
lemma existsPower (a : X ⟶ Spec (.of k)) :
    ∃ x : X ⟶ X, ∀ {R : CommRingCat.{u}} (f : Spec R ⟶ X),
      f ≫ x = powerSpec p n (f ≫ a) ≫ f := by
  let C := X.affineCover
  let t (i : C.I₀) := powerSpec p n (C.f i ≫ a) ≫ C.f i
  have fac (i : C.I₀) {R : CommRingCat.{u}} (g : Spec R ⟶ C.X i) :
      g ≫ t i = powerSpec p n (g ≫ C.f i ≫ a) ≫ g ≫ C.f i := by
    unfold t
    rw [← Category.assoc, powerNat p n (g ≫ C.f i ≫ a), Category.assoc]
  have compat (i j : C.I₀) :
      pullback.fst (C.f i) (C.f j) ≫ t i = pullback.snd _ _ ≫ t j := by
    apply (pullback (C.f i) (C.f j)).affineCover.hom_ext
    intro z
    rw [← Category.assoc _ _ (t i), ← Category.assoc _ _ (t j), fac, fac]
    simp only [Category.assoc, pullback.condition, pullback.condition_assoc]
  refine ⟨C.glueMorphisms t compat, ?_⟩
  intro R f
  apply Scheme.Cover.hom_ext (C.pullback₁ f)
  intro i
  apply ((C.pullback₁ f).X i).affineCover.hom_ext
  intro j
  let g := ((C.pullback₁ f).X i).affineCover.f j
  let b := g ≫ (C.pullback₁ f).f i
  let c := g ≫ C.pullbackHom f i
  have h : b ≫ f = c ≫ C.f i := by simp [b,c]
  change g ≫ _ ≫ _ = g ≫ _ ≫ _
  rw [← Category.assoc g, ← Category.assoc g]
  change b ≫ f ≫ _ = b ≫ powerSpec p n (f ≫ a) ≫ f
  rw [← Category.assoc, h, Category.assoc, C.ι_glueMorphisms, fac,
    ← Category.assoc b, powerNat p n (c ≫ C.f i ≫ a), Category.assoc _ b, h]

noncomputable def absolute (a : X ⟶ Spec (.of k)) := (existsPower p n a).choose

lemma absolute_spec (a : X ⟶ Spec (.of k)) (f : Spec R ⟶ X) :
    f ≫ absolute p n a = powerSpec p n (f ≫ a) ≫ f :=
  (existsPower p n a).choose_spec f

lemma absolute_nat (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k)) (f : X ⟶ Y) :
    absolute p n a ≫ f = f ≫ absolute p n b := by
  apply X.affineCover.hom_ext
  intro i
  rw [← Category.assoc, absolute_spec, Category.assoc,
    ← Category.assoc _ f, absolute_spec]
  rfl

instance absolute_surj (a : X ⟶ Spec (.of k)) : Surjective (absolute p n a) := by
  rw [surjective_iff]
  intro x
  let f := X.fromSpecResidueField x
  let z := IsLocalRing.closedPoint (X.residueField x)
  refine ⟨f z, ?_⟩
  rw [← Scheme.Hom.comp_apply, absolute_spec, Scheme.Hom.comp_apply,
    Subsingleton.elim (powerSpec p n (f ≫ a) z) z]
  exact X.fromSpecResidueField_apply x _

instance absolute_inj (a : X ⟶ Spec (.of k)) : UniversallyInjective (absolute p n a) := by
  apply (tfae_universallyInjective _).out 1 2 |>.mpr
  intro K _ f g h
  change f ≫ absolute p n a = g ≫ absolute p n a at h
  rw [absolute_spec, absolute_spec] at h
  let r := powerRing p n (f ≫ a)
  have : Flat (Spec.map r) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.Flat.of_isField (Field.toIsField K) _
  have : Surjective (Spec.map r) := by
    rw [surjective_iff]
    exact fun z => ⟨z, Subsingleton.elim _ _⟩
  exact (cancel_epi (Spec.map r)).mp h

def relative (a : X ⟶ Spec (.of k)) (U : X.Etale) :
    U ⟶ (change (absolute p n a)).obj U :=
  MorphismProperty.Over.homMk
    (pullback.lift (absolute p n (U.hom ≫ a)) U.hom (absolute_nat p n _ _ _))
    (pullback.lift_snd _ _ _) trivial

lemma relative_isIso (a : X ⟶ Spec (.of k)) (U : X.Etale) : IsIso (relative p n a U) := by
  have : AlgebraicGeometry.Etale U.hom := U.prop
  have : IsIso (relative p n a U).left :=
    relativeIso U.hom _ _ (absolute_nat p n (U.hom ≫ a) a U.hom)
  exact (MorphismProperty.Over.isoMk (A := U) (B := (change (absolute p n a)).obj U)
    (asIso (relative p n a U).left) (MorphismProperty.Over.w (relative p n a U))).isIso_hom

def absoluteChange (a : X ⟶ Spec (.of k)) : change (absolute p n a) ≅ 𝟭 _ :=
  (NatIso.ofComponents (fun U : X.Etale => by have := relative_isIso p n a U; exact asIso (relative p n a U)) (by
    intro U V f
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · change (f.left ≫ pullback.lift _ _ _) ≫ _ =
        (pullback.lift _ _ _ ≫ ((change _).map f).left) ≫ _
      simp only [Category.assoc, pullback.lift_fst]
      exact (absolute_nat p n (U.hom ≫ a) (V.hom ≫ a) f.left).symm.trans (by
        simp [MorphismProperty.Over.pullback])
    · exact (MorphismProperty.Over.w (f ≫ relative p n a V)).trans
        (MorphismProperty.Over.w (relative p n a U ≫ (change (absolute p n a)).map f)).symm)).symm

lemma boundedReverse (K : Type u) [Field K] [Algebra k K] [IsPurelyInseparable.HasExponent k K]
    (a : X ⟶ Spec (.of k)) :
    let f := pullback.fst a (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    ∃ s, Nonempty (change (s ≫ f) ≅ 𝟭 _) ∧ Nonempty (change (f ≫ s) ≅ 𝟭 _) := by
  intro f
  let q := ringExpChar k
  have : ExpChar k q := by unfold q; infer_instance
  have : ExpChar K q := expChar_of_injective_algebraMap (algebraMap k K).injective q
  let m := IsPurelyInseparable.exponent k K
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let b := pullback.snd a g ≫ g
  obtain ⟨r,hr,hr'⟩ := groundReverse k K q
  have hs {R : CommRingCat.{u}} (c : Spec R ⟶ Spec (.of k)) :
      absolute q m c = powerSpec q m c := by
    simpa only [Category.id_comp, Category.comp_id] using absolute_spec q m c (𝟙 _)
  have h₁ : absolute q m a ≫ a = a ≫ r ≫ g := by
    rw [absolute_nat q m a (𝟙 _) a, hs, hr]
    rfl
  have h₂ : absolute q m b ≫ pullback.snd a g = pullback.snd a g ≫ g ≫ r := by
    rw [absolute_nat q m b g, hs, hr']
    rfl
  obtain ⟨s,hs₁,hs₂⟩ := reverseProjection a g r _ _ h₁
    (absolute_nat q m b a _) h₂
  change ∃ s, Nonempty (change (s ≫ pullback.fst a g) ≅ 𝟭 _) ∧
    Nonempty (change (pullback.fst a g ≫ s) ≅ 𝟭 _)
  refine ⟨s,⟨?_⟩,⟨?_⟩⟩
  · rw [hs₁]
    exact absoluteChange q m a
  · rw [hs₂]
    exact absoluteChange q m b

lemma bounded (K : Type u) [Field K] [Algebra k K] [IsPurelyInseparable.HasExponent k K]
    (a : X ⟶ Spec (.of k)) (d : continuousChange.{u}) :
    (direct AddCommGrpCat.{u} d
      (pullback.fst a (Spec.map (CommRingCat.ofHom (algebraMap k K))))).IsEquivalence := by
  obtain ⟨s,⟨e⟩,⟨h⟩⟩ := boundedReverse K a
  exact directEquivalence d _ s e h

theorem bounded_invariance (K : Type u) [Field K] [Algebra k K]
    [IsPurelyInseparable.HasExponent k K] (Z : SchemeOverRing k)
    (d : continuousChange.{u}) (a : Adjoints AddCommGrpCat.{u} d)
    (P : Pull AddCommGrpCat.{u} d) (F : Sh Z.left AddCommGrpCat.{u}) (i : ℕ) :
    let f := projection Z (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    IsIso (along P ((a f).unit.app F) (identityObject Z.left) (overIdentity f).inv i) := by
  intro f
  have : (direct AddCommGrpCat.{u} d f).IsEquivalence := bounded K Z.hom d
  exact restriction P f a F _ _ i

open EtaFiniteSite
open private GeoVolumeTwo.EtaBasis.qcCover from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaBasis

section
variable [CompactSpace X] [QuasiSeparatedSpace X] (f : Y ⟶ X)
abbrev basisChange := (qcqs X).ι ⋙ change f

omit [CompactSpace X] [QuasiSeparatedSpace X] in
lemma basisCover (ess : ∀ U : Y.Etale, qcqs Y U →
    ∃ V : (qcqs X).FullSubcategory, Nonempty ((basisChange f).obj V ≅ U))
    (W : Y.Etale) : ∃ (ι : Type u) (V : ι → (qcqs X).FullSubcategory)
      (t : ∀ i, (basisChange f).obj (V i) ⟶ W),
      Sieve.ofArrows _ t ∈ Y.smallEtaleTopology W := by
  obtain ⟨ι,U,g,h⟩ := GeoVolumeTwo.EtaBasis.qcCover W
  choose V e using fun i => ess (U i).obj (U i).property
  let l (i : ι) := (e i).some
  refine ⟨ι,V,fun i => (l i).hom ≫ g i,Y.smallEtaleTopology.superset_covering ?_ h⟩
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro i
  exact (Sieve.mem_ofArrows_iff ..).mpr ⟨i,(l i).inv,by simp⟩

lemma dense [Surjective f] [(basisChange f).Full] [(basisChange f).Faithful]
    (ess : ∀ U : Y.Etale, qcqs Y U →
      ∃ V : (qcqs X).FullSubcategory, Nonempty ((basisChange f).obj V ≅ U))
    (d : continuousChange.{u}) : (direct AddCommGrpCat.{u} d f).IsEquivalence := by
  let B := basisChange f
  have : B.IsCoverDense Y.smallEtaleTopology := by
    constructor
    intro U
    obtain ⟨ι,V,g,h⟩ := basisCover f ess U
    refine Y.smallEtaleTopology.superset_covering ?_ h
    rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact fun i => ⟨⟨V i, 𝟙 _, g i, by simp⟩⟩
  have : B.IsDenseSubsite (qcTopology X) Y.smallEtaleTopology := by
    refine { functorPushforward_mem_iff := ?_ }
    intro U S
    obtain ⟨I,V,g,rfl⟩ := S.exists_eq_ofArrows
    rw [qcTopology, Functor.mem_inducedTopology_iff_of_isCoverDense,
      Sieve.functorPushforward_ofArrows, Sieve.functorPushforward_ofArrows,
      Scheme.ofArrows_mem_smallEtaleTopology_iff,
      Scheme.ofArrows_mem_smallEtaleTopology_iff]
    let T := (Scheme.Etale.forget X).obj U.obj
    have eq (i : I) : Set.range (B.map (g i)).left =
        projection T f ⁻¹' Set.range ((g i).hom.left) :=
      range_change f ((Scheme.Etale.forget X).map (g i).hom)
    simp_rw [eq]
    rw [← Set.preimage_iUnion]
    rw [Set.preimage_eq_univ_iff, Set.range_eq_univ.mpr (projection T f).surjective, Set.univ_subset_iff]
    rfl
  have : B.IsOneHypercoverDense.{u} (qcTopology X) Y.smallEtaleTopology :=
    Functor.IsOneHypercoverDense.of_hasPullbacks (basisCover f ess)
  let L := (qcqs X).ι.sheafPushforwardContinuous AddCommGrpCat.{u}
    (qcTopology X) X.smallEtaleTopology
  have : L.IsEquivalence := (EtaBasis.qcComparison X).choose_spec AddCommGrpCat.{u}
  have : (direct AddCommGrpCat.{u} d f ⋙ L).IsEquivalence :=
    Functor.isEquivalence_of_isOneHypercoverDense.{u} B (qcTopology X)
      Y.smallEtaleTopology AddCommGrpCat.{u}
  exact Functor.isEquivalence_of_comp_right _ L
end

abbrev changeIso {Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : h = f ≫ g) : change h ≅ change g ⋙ change f :=
  MorphismProperty.Over.pullbackComp f g h e

def Reversible (f : X ⟶ Y) : Prop :=
  ∃ s, Nonempty (change (s ≫ f) ≅ 𝟭 _) ∧ Nonempty (change (f ≫ s) ≅ 𝟭 _)

lemma reversible_change {f : X ⟶ Y} (h : Reversible f) : (change f).IsEquivalence := by
  obtain ⟨s,⟨a⟩,⟨b⟩⟩ := h
  exact (CategoryTheory.Equivalence.mk (change f) (change s)
    (a.symm ≪≫ changeIso rfl) ((changeIso rfl).symm ≪≫ b)).isEquivalence_functor

section
variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D) (hc : IsLimit c) (i : I)
    (he : ∀ {j : I} (a : j ⟶ i), (change (D.map a)).IsEquivalence)
include hc he

lemma limit_full {U V : (D.obj i).Etale} (hu : qcqs _ U)
    (a : (change (c.π.app i)).obj U ⟶ (change (c.π.app i)).obj V) :
    ∃ b : U ⟶ V, (change (c.π.app i)).map b = a := by
  obtain ⟨j,hj⟩ := eventual_arrow c hc hu a
  obtain ⟨g,hg⟩ := hj j (𝟙 _)
  have := he j.hom
  obtain ⟨b,rfl⟩ := (change (D.map j.hom)).map_surjective g
  refine ⟨b,?_⟩
  rw [← cancel_mono (bc c j V), ← hg]
  exact (cmp (c.w j.hom).symm).naturality b

lemma limit_faithful {U V : (D.obj i).Etale} (hu : qcqs _ U) (hv : qcqs _ V)
    (a b : U ⟶ V) (h : (change (c.π.app i)).map a = (change (c.π.app i)).map b) : a = b := by
  let F := Scheme.Etale.forget (D.obj i)
  obtain ⟨j,t,ht⟩ := equalities D c hc i _ _ ((good_iff U).mpr hu)
    ((good_iff V).mpr hv) (F.map a) (F.map b)
    (congrArg (Scheme.Etale.forget c.pt).map h)
  have := he t
  exact (change (D.map t)).map_injective ((Scheme.Etale.forget _).map_injective ht)
end

/-- Continuity on the qcqs basis. Descend maps and equalities to a stage, then
use the stage equivalences. For objects, the reverse scheme map ensures that the
chosen preimage remains qcqs. -/
lemma limit_equivalence {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (c : Cone D) (hc : IsLimit c) (f : c.pt ⟶ X) [Surjective f]
    (t : ∀ i, D.obj i ⟶ X) (w : ∀ i, f = c.π.app i ≫ t i)
    (v : ∀ {i j} (a : j ⟶ i), t j = D.map a ≫ t i)
    (r : ∀ i, Reversible (t i)) (d : continuousChange.{u}) :
    (direct AddCommGrpCat.{u} d f).IsEquivalence := by
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
  have et (j : I) := reversible_change (r j)
  have he {j : I} (a : j ⟶ i) : (change (D.map a)).IsEquivalence := by
    have := Functor.isEquivalence_of_iso (changeIso (v a))
    exact Functor.isEquivalence_of_comp_left (change (t i)) _
  let e := changeIso (w i)
  have : (basisChange f).Full := by
    constructor
    intro U V a
    obtain ⟨b,hb⟩ := limit_full c hc i he (qcqs_change (t i) U.property)
      ((e.app U.obj).inv ≫ a ≫ (e.app V.obj).hom)
    obtain ⟨g,rfl⟩ := (change (t i)).map_surjective b
    refine ⟨(qcqs X).homMk g, ?_⟩
    change (change f).map g = a
    rw [← cancel_mono (e.hom.app V.obj), e.hom.naturality]
    change _ ≫ (change (c.π.app i)).map ((change (t i)).map g) = _
    rw [hb, Iso.app_inv, Iso.app_hom, Iso.hom_inv_id_app_assoc]
  have : (basisChange f).Faithful := by
    constructor
    intro U V a b hab
    apply (qcqs X).ι.map_injective
    apply (change (t i)).map_injective
    apply limit_faithful c hc i he (qcqs_change (t i) U.property) (qcqs_change (t i) V.property)
    change (change f).map a.hom = (change f).map b.hom at hab
    apply (cancel_epi (e.hom.app U.obj)).mp
    exact (e.hom.naturality a.hom).symm.trans
      ((congrArg (fun z => z ≫ e.hom.app V.obj) hab).trans (e.hom.naturality b.hom))
  apply dense f _ d
  intro U hu
  obtain ⟨j,V,hv,⟨l⟩⟩ := descendObject D c hc U hu
  obtain ⟨s,_,⟨z⟩⟩ := r j
  let W := (change s).obj V
  let m : (change (t j)).obj W ≅ V := ((changeIso rfl).symm ≪≫ z).app V
  exact ⟨⟨W,qcqs_change s hv⟩,⟨(changeIso (w j)).app W ≪≫ (change (c.π.app j)).mapIso m ≪≫ l⟩⟩

section
variable {S₀ : Scheme.{u}} (a : X ⟶ S₀) {I : Type u} [Category.{u} I]
    {D : I ⥤ Scheme.{u}} (c : Cone D) (b : D ⟶ (Functor.const I).obj S₀)
    (g : c.pt ⟶ S₀) (w : ∀ i, c.π.app i ≫ b.app i = g)

@[simps]
def products : I ⥤ Scheme.{u} where
  obj i := pullback a (b.app i)
  map {i j} h := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ D.map h)
    (by erw [Category.assoc, b.naturality, Functor.const_obj_map, Category.comp_id,
      pullback.condition])
  map_id _ := by apply pullback.hom_ext <;> simp
  map_comp _ _ := by apply pullback.hom_ext <;> simp

@[simps]
def productCone : Cone (products a b) where
  pt := pullback a g
  π.app i := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ c.π.app i)
    (by rw [Category.assoc, w, pullback.condition])
  π.naturality _ _ _ := by apply pullback.hom_ext <;> simp

def productLimit [IsCofiltered I] (hc : IsLimit c) : IsLimit (productCone a c b g w) := by
  have := IsCofiltered.isConnected I
  let α : products a b ⟶ D := { app i := pullback.snd _ _, naturality := by intros; simp }
  refine isLimitOfIsPullbackOfIsConnected α _ c
    { hom := pullback.snd a g, w := by intro i; simp [α] } (fun i => ?_) hc
  change IsPullback _ (pullback.snd a g) (pullback.snd a (b.app i)) (c.π.app i)
  apply IsPullback.of_right _ (by simp) (IsPullback.of_hasPullback a (b.app i))
  simp only [productCone_π_app, pullback.lift_fst, w]
  exact IsPullback.of_hasPullback _ _

include w in
lemma product_equivalence [IsCofiltered I] [CompactSpace X] [QuasiSeparatedSpace X]
    [Surjective g] [∀ i, IsAffineHom (b.app i)] [∀ {i j} (h : i ⟶ j), IsAffineHom (D.map h)]
    (hc : IsLimit c) (r : ∀ i, Reversible (pullback.fst a (b.app i)))
    (d : continuousChange.{u}) :
    (direct AddCommGrpCat.{u} d (pullback.fst a g)).IsEquivalence := by
  have h₁ (i : I) : CompactSpace ((products a b).obj i) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst a (b.app i))
  have h₂ (i : I) : QuasiSeparatedSpace ((products a b).obj i) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst a (b.app i))
  have h₃ {i j : I} (h : i ⟶ j) : IsAffineHom ((products a b).map h) := by
    have H : IsPullback ((products a b).map h) (pullback.snd a (b.app i))
        (pullback.snd a (b.app j)) (D.map h) := by
      apply IsPullback.of_right _ (by simp) (IsPullback.of_hasPullback a (b.app j))
      simp only [products_map, pullback.lift_fst, b.naturality, Functor.const_obj_map]
      exact IsPullback.of_hasPullback _ _
    exact MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip inferInstance
  exact limit_equivalence (productCone a c b g w) (productLimit a c b g w hc)
    (pullback.fst a g) (fun i => pullback.fst a (b.app i))
    (fun i => by simp) (fun h => by simp) r d
end

section
variable (k K : Type u) [Field k] [Field K] [Algebra k K]

abbrev sub (s : Finset K) := IntermediateField.adjoin k (s : Set K)

def fields : Finset K ⥤ CommRingCat.{u} where
  obj s := .of (sub k K s)
  map {s t} h := CommRingCat.ofHom
    (IntermediateField.inclusion (show sub k K s ≤ sub k K t from
      IntermediateField.adjoin.mono k _ _ (Finset.coe_subset.mpr (leOfHom h)))).toRingHom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def fieldUnion : Cocone (fields k K) where
  pt := .of K
  ι.app s := CommRingCat.ofHom (sub k K s).val.toRingHom
  ι.naturality _ _ _ := by ext; rfl

/-- Every element lies in the subfield generated by its singleton, and all
transition maps are inclusions. -/
def fieldColimit : IsColimit (fieldUnion k K) := by
  classical
  have : ReflectsColimitsOfShape (Finset K) (forget CommRingCat.{u}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  apply isColimitOfReflects (forget CommRingCat)
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    let y : sub k K ({x} : Finset K) := ⟨x, IntermediateField.subset_adjoin k _ (by simp)⟩
    exact ⟨{x}, y, rfl⟩
  · intro s x y h
    have : x = y := Subtype.ext h
    exact ⟨s,𝟙 s, by rw [this]⟩

abbrev spectra := (fields k K).op ⋙ Scheme.Spec
abbrev spectrumCone : Cone (spectra k K) := Scheme.Spec.mapCone (fieldUnion k K).op

def ground : spectra k K ⟶ (Functor.const _).obj (Spec (.of k)) where
  app i := Spec.map (CommRingCat.ofHom (algebraMap k (sub k K i.unop)))
  naturality i j h := by
    erw [Functor.const_obj_map, Category.comp_id]
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    rfl

abbrev extensionMap := Spec.map (CommRingCat.ofHom (algebraMap k K))

lemma ground_eq (i : (Finset K)ᵒᵖ) :
    (spectrumCone k K).π.app i ≫ (ground k K).app i = extensionMap k K := by
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  rfl

lemma pure_equivalence [IsPurelyInseparable k K] [CompactSpace X] [QuasiSeparatedSpace X]
    (a : X ⟶ Spec (.of k)) (d : continuousChange.{u}) :
    (direct AddCommGrpCat.{u} d (pullback.fst a (extensionMap k K))).IsEquivalence := by
  classical
  have : Surjective (extensionMap k K) := by
    rw [surjective_iff]
    exact fun z => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩
  have h₁ (i : (Finset K)ᵒᵖ) : IsAffineHom ((ground k K).app i) := by
    change IsAffineHom (Spec.map _)
    infer_instance
  have h₂ {i j : (Finset K)ᵒᵖ} (h : i ⟶ j) : IsAffineHom ((spectra k K).map h) := by
    change IsAffineHom (Spec.map _)
    infer_instance
  refine product_equivalence a (spectrumCone k K) (ground k K) (extensionMap k K)
    (ground_eq k K) (isLimitOfPreserves Scheme.Spec (fieldColimit k K).op) ?_ d
  intro i
  exact boundedReverse (sub k K i.unop) a
end

/-- The comparison holds for every choice of the upstream pullback data. -/
theorem invariance : Specs.GeoVolumeTwo.EtaInseparable.invariance.{u} := by
  intro k K _ _ _ _ Z _ _ d a P F n f
  have : (direct AddCommGrpCat.{u} d f).IsEquivalence := pure_equivalence k K Z.hom d
  exact restriction P f a F _ _ n

/-- The parameters of the restriction map are available in every universe. -/
lemma comparisonData :
    ∃ d : continuousChange.{u}, Nonempty (Adjoints AddCommGrpCat.{u} d) ∧
      Nonempty (Pull AddCommGrpCat.{u} d) := by
  let d : continuousChange.{u} := EtaImages.continuity.1
  obtain ⟨P,_⟩ := ETAA08.groups d
  exact ⟨d,EtaImages.groups.1.1 d,⟨P⟩⟩

end GeoVolumeTwo.EtaInseparable
