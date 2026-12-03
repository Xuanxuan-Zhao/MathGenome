import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.CoverHomologyComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeHurewicz
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import Mathlib.RepresentationTheory.Coinvariants
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations
import Batteries.Tactic.OpenPrivate

/-! For the relative singular chains of the lifted mapping cylinder, exactness
in lower degrees splits the inclusion of cycles at the first possible homology
degree. This splitting survives tensoring with the augmentation module. The pair
sequence makes the action of two successive deck differences zero, so vanishing
of the resulting coinvariants forces vanishing of the cover homology. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped MonoidAlgebra

universe u

namespace KTheoryFoundations.CoverHomologyComparison

open CoverHomologySpec
open P103.BalancedTensor

section Chains

variable {R : Type u} [Ring R] (K : ChainComplex (ModuleCat.{u} R) ℤ)

private lemma intNext (i j : ℤ) (h : j + 1 = i) :
    (ComplexShape.down ℤ).next i = j :=
  (ComplexShape.down ℤ).next_eq' h

private lemma intPrev (i j : ℤ) (h : j + 1 = i) :
    (ComplexShape.down ℤ).prev j = i :=
  (ComplexShape.down ℤ).prev_eq' h

/-- In a nonnegative projective chain complex, exactness below a degree makes
the cycles in that degree a retract of the chain group. -/
private lemma cycles_split (n : ℕ) (hneg : IsZero (K.X (-1)))
    (hproj : ∀ m : ℕ, Projective (K.X (m : ℤ)))
    (hex : ∀ m < n, K.ExactAt (m : ℤ)) :
    ∃ r : K.X (n : ℤ) ⟶ K.cycles (n : ℤ), K.iCycles (n : ℤ) ≫ r = 𝟙 _ := by
  induction n with
  | zero =>
    let i := K.iCycles (0 : ℤ)
    have h : IsIso i := K.isIso_iCycles 0 (-1) (intNext 0 (-1) (by omega)) (hneg.eq_of_tgt _ _)
    exact ⟨inv i, IsIso.hom_inv_id i⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih (fun m hm => hex m (Nat.lt_succ_of_lt hm))
    have := hproj n
    have : Projective (K.cycles (n : ℤ)) :=
      (show Retract (K.cycles (n : ℤ)) (K.X (n : ℤ)) from ⟨K.iCycles _, r, hr⟩).projective
    let d := K.toCycles ((n + 1 : ℕ) : ℤ) (n : ℤ)
    have : Epi d := by
      have h := (hex n (Nat.lt_succ_self n)).epi_toCycles
      have hp := intPrev ((n + 1 : ℕ) : ℤ) (n : ℤ) (by omega)
      unfold d
      rw [← hp]
      exact h
    let s := Projective.factorThru (𝟙 (K.cycles (n : ℤ))) d
    have hs : s ≫ d = 𝟙 _ := Projective.factorThru_comp _ _
    let k := 𝟙 (K.X ((n + 1 : ℕ) : ℤ)) - d ≫ s
    have hk : k ≫ K.d ((n + 1 : ℕ) : ℤ) (n : ℤ) = 0 := by
      have hd : d ≫ K.iCycles (n : ℤ) = K.d ((n + 1 : ℕ) : ℤ) (n : ℤ) := K.toCycles_i _ _
      rw [← hd, ← Category.assoc]
      have he : k ≫ d = 0 := by
        simp only [k, Preadditive.sub_comp, Category.id_comp, Category.assoc,
          hs, Category.comp_id, sub_self]
      rw [he, zero_comp]
    let t := K.liftCycles k (n : ℤ) (intNext _ _ (by omega)) hk
    refine ⟨t, ?_⟩
    apply (cancel_mono (K.iCycles ((n + 1 : ℕ) : ℤ))).mp
    have hz : K.iCycles ((n + 1 : ℕ) : ℤ) ≫ d = 0 := by
      apply (cancel_mono (K.iCycles (n : ℤ))).mp
      simp [d]
    simp only [Category.assoc, liftCycles_i, Category.id_comp, t]
    dsimp only [k]
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hz, zero_comp, sub_zero]

/-- Exactness after tensoring kills each pure tensor with a homology class in
any degree where the original cycles split off. -/
private lemma tensor_exact_kills_homology_classes (K : ChainComplex (ModuleCat.{u} R) ℤ)
    {M : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M] (a : M) (n : ℕ)
    (hr : ∃ r : K.X (n : ℤ) ⟶ K.cycles (n : ℤ), K.iCycles (n : ℤ) ≫ r = 𝟙 _)
    (he : (((rightTensor R M).mapHomologicalComplex (ComplexShape.down ℤ)).obj K).ExactAt (n : ℤ)) :
    ∀ x : K.homology (n : ℤ), tmul R a x = 0 := by
  let F := rightTensor.{0,u,u} R M
  let L := (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K
  obtain ⟨r, hr⟩ := hr
  let i := K.iCycles (n : ℤ)
  let d := K.toCycles ((n + 1 : ℕ) : ℤ) (n : ℤ)
  let π := K.homologyπ (n : ℤ)
  intro x
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective π).mp inferInstance x
  have hcycle : L.d (n : ℤ) ((n : ℤ) - 1) (tmul R a (i z)) = 0 := by
    have hi := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (K.iCycles_d (n : ℤ) ((n : ℤ) - 1))) z
    change K.d (n : ℤ) ((n : ℤ) - 1) (i z) = 0 at hi
    change tmul R a (K.d (n : ℤ) ((n : ℤ) - 1) (i z)) = 0
    rw [hi, tmul_zero]
  have hh : (L.sc' ((n + 1 : ℕ) : ℤ) (n : ℤ) ((n : ℤ) - 1)).Exact :=
    (L.exactAt_iff' _ _ _ (intPrev _ _ (by omega)) (intNext _ _ (by omega))).mp he
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp hh _ hcycle
  change F.map (K.d ((n + 1 : ℕ) : ℤ) (n : ℤ)) b = tmul R a (i z) at hb
  have hi : Function.Injective (F.map i) := by
    have h : F.map i ≫ F.map r = 𝟙 _ := by rw [← F.map_comp, hr, F.map_id]
    exact (ModuleCat.mono_iff_injective _).mp (SplitMono.mono ⟨F.map r, h⟩)
  have hz : F.map d b = tmul R a z := by
    apply hi
    change (F.map d ≫ F.map i) b = tmul R a (i z)
    rw [← F.map_comp, K.toCycles_i]
    exact hb
  have hπ : F.map d ≫ F.map π = 0 := by
    rw [← F.map_comp, K.toCycles_comp_homologyπ, F.map_zero]
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hπ) b
  change F.map π (F.map d b) = 0 at h
  rw [hz] at h
  exact h

end Chains

section Coinvariants

variable {G : Type u} [Group G]

private lemma augmentation_single (g : G) (z : ℤ) :
    augmentation (MonoidAlgebra.single g z) = z := by
  change MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ) (MonoidAlgebra.single g z) = z
  rw [MonoidAlgebra.lift_single]
  simp

/-- For a module on which all products of two deck differences vanish, the
augmentation tensor detects every nonzero homology group. -/
private lemma isZero_of_trivial_tensor (V : ModuleCat.{u} ℤ[G])
    (hsq : ∀ (g h : G) (x : V),
      MonoidAlgebra.of ℤ G g • (MonoidAlgebra.of ℤ G h • x - x) =
        MonoidAlgebra.of ℤ G h • x - x)
    (ht : letI := trivialRight (Q := G)
      ∀ x : V, tmul ℤ[G] (1 : ℤ) x = 0) : IsZero V := by
  letI := trivialRight (Q := G)
  let ρ := Representation.ofModule' (k := ℤ) (G := G) V
  have hρ (g : G) (x : V) : ρ g x = MonoidAlgebra.of ℤ G g • x := by
    simp only [ρ, Representation.ofModule', MonoidAlgebra.lift_symm_apply,
      MonoidAlgebra.of_apply, Algebra.lsmul_apply]
  let q := Representation.Coinvariants.mk ρ
  have hbalance (r : ℤ[G]) (x : V) : q (r • x) = augmentation r • q x := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r s hr hs => simp only [add_smul, map_add, hr, hs]
    | single g z =>
      rw [augmentation_single, ← MonoidAlgebra.smul_of, smul_assoc, map_smul, ← hρ]
      exact congrArg (fun y => z • y) (Representation.Coinvariants.mk_self_apply ρ g x)
  let f : Tensor ℤ[G] ℤ V →+ ρ.Coinvariants := lift (Pairing.ofFun
    (fun (a : ℤ) (x : V) => a • q x)
    (fun _ _ _ => add_smul _ _ _) (fun a x y => by simp [smul_add])
    (fun r a x => by
      change (augmentation r * a) • q x = a • q (r • x)
      rw [hbalance, smul_smul, mul_comm]))
  have hmem (x : V) : x ∈ Representation.Coinvariants.ker ρ := by
    apply (Representation.Coinvariants.mk_eq_zero ρ).mp
    have hx := congrArg f (ht x)
    simpa [f, Pairing.ofFun] using hx
  have hfixed (g : G) (x : V) : ρ g x = x := by
    have hle : Representation.Coinvariants.ker ρ ≤ LinearMap.ker (ρ g - 1) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨h, y⟩, rfl⟩
      change ((ρ g - 1) (ρ h y - y)) = 0
      rw [LinearMap.sub_apply, sub_eq_zero]
      change ρ g (ρ h y - y) = ρ h y - y
      simp only [hρ]
      exact hsq g h y
    have hh := hle (hmem x)
    change ((ρ g - 1) x) = 0 at hh
    simpa only [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] using hh
  have hbot : Representation.Coinvariants.ker ρ ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, x⟩, rfl⟩
    simp [hfixed]
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have hz (x : V) : x = 0 := by
    have hx := hbot (hmem x)
    simpa only [Submodule.mem_bot] using hx
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

private lemma acyclic_of_trivial_tensor (K : ChainComplex (ModuleCat.{u} ℤ[G]) ℤ)
    (hneg : ∀ i < 0, IsZero (K.X i)) (hproj : ∀ n : ℕ, Projective (K.X (n : ℤ)))
    (hsq : ∀ (n : ℕ) (g h : G) (x : K.homology (n : ℤ)),
      MonoidAlgebra.of ℤ G g • (MonoidAlgebra.of ℤ G h • x - x) =
        MonoidAlgebra.of ℤ G h • x - x)
    (ht : letI := trivialRight (Q := G)
      (((rightTensor ℤ[G] ℤ).mapHomologicalComplex (ComplexShape.down ℤ)).obj K).Acyclic) :
    K.Acyclic := by
  have hn (n : ℕ) : K.ExactAt (n : ℤ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      letI := trivialRight (Q := G)
      apply (K.exactAt_iff_isZero_homology _).mpr
      exact isZero_of_trivial_tensor _ (hsq n) (tensor_exact_kills_homology_classes K 1 n
        (cycles_split K n (hneg _ (by omega)) hproj ih) (ht _))
  intro i
  cases i with
  | ofNat n => exact hn n
  | negSucc n => exact HomologicalComplex.ExactAt.of_isZero (hneg _ (by omega))

end Coinvariants


section Pairs

open Set TopologyModelSpec P202Specs.RelativeSingularChains P202Specs.Topology

private lemma pairShortExact (P : SpacePair.{u}) : (sequence integralChains P).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (P202.RelativeSingularChains.sequence_shortExact integralChains P)

private lemma pair_acyclic_iff (P : SpacePair.{u}) :
    (ordinary ℤ ℤ P).Acyclic ↔ ∀ n : ℤ, IsIso ((integralHomology n).map P.inclusion) := by
  let S := sequence integralChains P
  let hs := pairShortExact P
  have rel (n : ℤ) : (ComplexShape.down ℤ).Rel n (n - 1) := by
    change n - 1 + 1 = n
    omega
  constructor
  · intro h n
    have h₂ := (ShortComplex.moduleCat_exact_iff _).mp (hs.homology_exact₂ n)
    have h₁ := (ShortComplex.moduleCat_exact_iff _).mp (hs.homology_exact₁ (n + 1) n (by simp))
    have hb : Function.Bijective (homologyMap S.f n) := by
      constructor
      · apply (injective_iff_map_eq_zero (homologyMap S.f n).hom).mpr
        intro x hx
        obtain ⟨z, hz⟩ := h₁ x hx
        have : Subsingleton (S.X₃.homology (n + 1)) :=
          ModuleCat.isZero_iff_subsingleton.mp ((h (n + 1)).isZero_homology)
        have : z = 0 := Subsingleton.elim _ _
        rw [this, map_zero] at hz
        exact hz.symm
      · intro x
        have : Subsingleton (S.X₃.homology n) :=
          ModuleCat.isZero_iff_subsingleton.mp ((h n).isZero_homology)
        have hx : homologyMap S.g n x = 0 := Subsingleton.elim _ _
        exact h₂ x hx
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hb
  · intro h n
    apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    apply ModuleCat.isZero_iff_subsingleton.mpr
    have hh (i : ℤ) : Function.Bijective (homologyMap S.f i) :=
      (ConcreteCategory.isIso_iff_bijective _).mp (h i)
    have zero (x : S.X₃.homology n) : x = 0 := by
      have hx : hs.δ n (n - 1) (rel n) x = 0 := by
        apply (hh (n - 1)).injective
        have he := congrArg (fun f => f x) (hs.δ_comp n (n - 1) (rel n))
        change homologyMap S.f (n - 1) (hs.δ n (n - 1) (rel n) x) = 0 at he
        simpa only [map_zero] using he
      obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
        (hs.homology_exact₃ n (n - 1) (rel n)) x hx
      obtain ⟨z, rfl⟩ := (hh n).surjective y
      exact hy.symm.trans (by
        change (homologyMap S.f n ≫ homologyMap S.g n) z = 0
        rw [← homologyMap_comp, S.zero, homologyMap_zero]
        rfl)
    exact ⟨fun x y => (zero x).trans (zero y).symm⟩

private lemma homologyFixed_of_commutes {X Y : TopCat.{u}} (g : X ⟶ Y)
    (a : X ⟶ X) (b : Y ⟶ Y) (hc : a ≫ g = g ≫ b) (n : ℤ)
    [IsIso ((integralHomology n).map g)]
    (h : (integralHomology n).map b = 𝟙 _) :
    (integralHomology n).map a = 𝟙 _ := by
  apply (cancel_mono ((integralHomology n).map g)).mp
  rw [← Functor.map_comp, hc, Functor.map_comp, h, Category.id_comp, Category.comp_id]

private lemma pair_deck_differences {P : SpacePair.{u}} (a b : P ⟶ P)
    (ha : ∀ n : ℤ, (integralHomology n).map a.map = 𝟙 _)
    (hb : ∀ n : ℤ, (integralHomology n).map b.restrict = 𝟙 _)
    (n : ℤ) (x : (ordinary ℤ ℤ P).homology n) :
    let D (c : P ⟶ P) : (ordinary ℤ ℤ P).homology n ⟶ (ordinary ℤ ℤ P).homology n :=
      homologyMap (integralRelativeFunctor.map c) n
    D a (D b x - x) = D b x - x := by
  dsimp only
  let hs := pairShortExact P
  have hr : (ComplexShape.down ℤ).Rel n (n - 1) := by
    change n - 1 + 1 = n
    omega
  let δ := hs.δ n (n - 1) hr
  obtain ⟨_, _, hnat⟩ := P202.RelativeSingularChains.ordinary_les ℤ ℤ
  have hbn := (hnat P P b).2.2 n (n - 1) hr
  change δ ≫ (integralHomology (n - 1)).map b.restrict =
    homologyMap (integralRelativeFunctor.map b) n ≫ δ at hbn
  rw [hb] at hbn
  change δ ≫ 𝟙 ((sequence integralChains P).X₁.homology (n - 1)) = _ at hbn
  rw [Category.comp_id] at hbn
  let db : (ordinary ℤ ℤ P).homology n ⟶ (ordinary ℤ ℤ P).homology n :=
    homologyMap (integralRelativeFunctor.map b) n
  let da : (ordinary ℤ ℤ P).homology n ⟶ (ordinary ℤ ℤ P).homology n :=
    homologyMap (integralRelativeFunctor.map a) n
  change da (db x - x) = db x - x
  have hd : δ (db x - x) = 0 := by
    have hh := congrArg (fun f => f x) hbn
    change δ x = δ (db x) at hh
    rw [map_sub, ← hh, sub_self]
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (hs.homology_exact₃ n (n - 1) hr) _ hd
  change homologyMap (projection integralChains P) n y = _ at hy
  have han := (hnat P P a).2.1 n
  change homologyMap (projection integralChains P) n ≫
    homologyMap (integralRelativeFunctor.map a) n =
      (integralHomology n).map a.map ≫ homologyMap (projection integralChains P) n at han
  rw [ha] at han
  change _ = 𝟙 ((sequence integralChains P).X₂.homology n) ≫
    homologyMap (projection integralChains P) n at han
  rw [Category.id_comp] at han
  rw [← hy]
  exact congrArg (fun f => f y) han

open private integralScalar integralChainScalar integralHomologyIso_comm_scalar
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology

private lemma cover_relative_acyclic {Y E : TopCat.{u}} (p : C(E, Y))
    {G : Type u} [Group G] (a : G →* deck p) (h : IsRegular p a) (A : Set Y)
    (hbase : (ordinary ℤ ℤ (downstairsPair A)).Acyclic)
    (habs : ∀ (g : G) (n : ℤ),
      (integralHomology n).map ((liftedPairAction p a A g).asHom.map) = 𝟙 _)
    (hsub : ∀ (g : G) (n : ℤ),
      (integralHomology n).map ((liftedPairAction p a A g).asHom.restrict) = 𝟙 _) :
    (ordinary ℤ ℤ (liftedPair p A)).Acyclic := by
  let K := singularChains p a A
  letI := trivialRight (Q := G)
  let U := ModuleCat.restrictScalars.{u} (Int.castRingHom ℤ[G])
  obtain ⟨e, he⟩ := CoverHomology.integralCoverComparison p a A
  have commute (g : G) : (integralChainScalar (MonoidAlgebra.of ℤ G g)).app K ≫ e.hom =
      e.hom ≫ integralRelativeFunctor.map (liftedPairAction p a A g).asHom := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact he i g x
  let t (n : ℤ) := (CoverHomology.integralHomologyIso K n).symm ≪≫ homologyMapIso e n
  have action (n : ℤ) (g : G) (x : K.homology n) :
      (t n).hom (MonoidAlgebra.of ℤ G g • x) =
        homologyMap (integralRelativeFunctor.map (liftedPairAction p a A g).asHom) n ((t n).hom x) := by
    have h₁ := integralHomologyIso_comm_scalar K (MonoidAlgebra.of ℤ G g) n
    have h₂ : (integralScalar (MonoidAlgebra.of ℤ G g)).app (K.homology n) ≫
        (CoverHomology.integralHomologyIso K n).inv =
      (CoverHomology.integralHomologyIso K n).inv ≫
        homologyMap ((integralChainScalar (MonoidAlgebra.of ℤ G g)).app K) n := by
      rw [← cancel_mono (CoverHomology.integralHomologyIso K n).hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.assoc, h₁, Iso.inv_hom_id_assoc]
    let d : ordinary ℤ ℤ (liftedPair p A) ⟶ ordinary ℤ ℤ (liftedPair p A) :=
      integralRelativeFunctor.map (liftedPairAction p a A g).asHom
    have h₃ : homologyMap ((integralChainScalar (MonoidAlgebra.of ℤ G g)).app K) n ≫
        homologyMap e.hom n = homologyMap e.hom n ≫ homologyMap d n := by
      rw [← homologyMap_comp, ← homologyMap_comp]
      exact congrArg (fun f => homologyMap f n) (commute g)
    have hh : (integralScalar (MonoidAlgebra.of ℤ G g)).app (K.homology n) ≫ (t n).hom =
        (t n).hom ≫ homologyMap d n := by
      change _ ≫ ((CoverHomology.integralHomologyIso K n).inv ≫ homologyMap e.hom n) =
        ((CoverHomology.integralHomologyIso K n).inv ≫ homologyMap e.hom n) ≫ _
      rw [← Category.assoc, h₂, Category.assoc, h₃, ← Category.assoc]
    exact congrArg (fun f => f (show U.obj (K.homology n) from x)) hh
  have hK : K.Acyclic := by
    apply acyclic_of_trivial_tensor K
      (CoverHomology.singularChains_negative p a A)
      (fun n => CoverHomology.singularChains_projective p a h A n)
    · intro n g j x
      apply (ConcreteCategory.bijective_of_isIso (t (n : ℤ)).hom).injective
      rw [action]
      have hx : (t (n : ℤ)).hom (MonoidAlgebra.of ℤ G j • x - x) =
          (t (n : ℤ)).hom (MonoidAlgebra.of ℤ G j • x) - (t (n : ℤ)).hom x :=
        ((t (n : ℤ)).hom.hom.map_sub (MonoidAlgebra.of ℤ G j • x) x)
      rw [hx, action]
      exact pair_deck_differences _ _ (habs g) (hsub j) _ _
    · obtain ⟨e₀, _⟩ := CoverHomology.trivialComparison p a h A
      intro i
      let Uℤ := ModuleCat.uliftFunctor.{u,u} ℤ
      have hz : ((Uℤ.mapHomologicalComplex (ComplexShape.down ℤ)).obj
          (ordinary ℤ ℤ (downstairsPair A))).ExactAt i :=
        ModuleCat.uliftFunctor_map_exact ℤ _ (hbase i)
      have hmap := hz.of_iso e₀.symm
      exact (ShortComplex.exact_map_iff_of_faithful _ Uℤ).mp hmap
  intro i
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
  exact (U.map_isZero ((hK i).isZero_homology)).of_iso (t i).symm

end Pairs


section Topology

open Set _root_.Topology TopologyModelSpec CoverSpec CoverHomologyComparisonSpec
open scoped ContinuousMap
open P202Specs.Topology P202Specs.RelativeSingularChains P202.Cellular
open P202.Topology.MappingCylinder

open private pullbackCylinderEquiv fiberPullbackEquiv fiberPullbackEquiv_deck
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Covers

private lemma homotopyEquiv_homologyIso {X Y : TopCat.{u}} (e : X ≃ₕ Y) (n : ℤ) :
    IsIso ((integralHomology n).map (TopCat.ofHom e.toFun)) := by
  obtain ⟨h⟩ := e.left_inv
  obtain ⟨k⟩ := e.right_inv
  exact (P202.PrismHomotopy.equivalence ℤ ℤ
    (TopCat.ofHom e.toFun) (TopCat.ofHom e.invFun) h k n).1

private def homeomorphOntoSubspace {X Y : TopCat.{u}} {f : C(X, Y)} (hf : IsEmbedding f)
    {A : Set Y} (hA : range f = A) : X ≃ₜ A :=
  hf.toHomeomorph.trans (Homeomorph.setCongr hA)

private lemma pullback_regular {X Y E : TopCat.{u}} (f : C(X, Y)) (p : C(E, Y))
    (hp : IsRegular p (MonoidHom.id (deck p))) :
    IsRegular (Y := X) (E := TopCat.of (CoverPullback f p))
      (pullbackProjection f p) (pullbackDeck f p) := by
  refine ⟨KTheoryFoundations.Topology.coverPullback f p hp.1, fun x a b => ?_⟩
  let e := fiberPullbackEquiv f p x
  obtain ⟨d, hd, hd'⟩ := hp.2 (f x) (e a) (e b)
  refine ⟨d, e.injective ((fiberPullbackEquiv_deck f p x d a).trans hd), fun d' h' => ?_⟩
  exact hd' d' ((fiberPullbackEquiv_deck f p x d' a).symm.trans (congrArg e h'))

private lemma universalDeck_conjugated {X : TopCat.{u}} {x : X} {E : TopCat.{u}}
    (p : C(E, X)) (e : E ≃ₜ UniversalCover x) (he : ∀ z, universalEndpoint x (e z) = p z)
    (ht : TrivialUniversalDeckAction x) (d : deck p) (n : ℤ) :
    (integralHomology n).map (TopCat.ofHom ⟨d.val, d.val.continuous⟩ : E ⟶ E) = 𝟙 _ := by
  let c : deck (universalEndpoint x) :=
    ⟨(e.symm.trans d.val).trans e, by
      funext z
      change universalEndpoint x (e (d.val (e.symm z))) = universalEndpoint x z
      rw [he, deck_projection p d, ← he, e.apply_symm_apply]⟩
  let F := (TopCat.isoOfHomeo (X := E) (Y := TopCat.of (UniversalCover x)) e).hom
  refine homologyFixed_of_commutes F _ (TopCat.ofHom ⟨c.val, c.val.continuous⟩) ?_ n (ht c n)
  ext z
  change e (d.val z) = e (d.val (e.symm (e z)))
  rw [e.symm_apply_apply]

private lemma bijective_induced_at {X Y : TopCat.{u}} [PathConnectedSpace X] (f : X ⟶ Y)
    (x : X) (hx : Function.Bijective (⟨f.hom, rfl⟩ : BasedMap x (f x)).induced)
    (x' : X) : Function.Bijective (⟨f.hom, rfl⟩ : BasedMap x' (f x')).induced := by
  let a := PathConnectedSpace.somePath x x'
  let A := changeBasepoint a
  let B := changeBasepoint (a.map f.hom.continuous)
  have h : (⟨f.hom, rfl⟩ : BasedMap x (f x)).induced ∘ A =
      B ∘ (⟨f.hom, rfl⟩ : BasedMap x' (f x')).induced :=
    funext (P202.Topology.inducedChangeBasepoint f.hom a)
  exact (B.bijective.of_comp_iff' _).mp (h ▸ hx.comp A.bijective)

private lemma piZero_bijective {X Y : TopCat.{u}} [PathConnectedSpace X]
    [PathConnectedSpace Y] (f : C(X, Y)) (x : X) : Function.Bijective (piZeroMap f) := by
  have hx := (pathConnectedSpace_iff_zerothHomotopy).mp (inferInstance : PathConnectedSpace X)
  have hy := (pathConnectedSpace_iff_zerothHomotopy).mp (inferInstance : PathConnectedSpace Y)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨Quotient.mk _ x, Subsingleton.elim _ _⟩⟩

private lemma piOne_bijective {X Y : TopCat.{u}} {x : X} {y : Y}
    (f : BasedMap x y) (hf : Function.Bijective f.induced) :
    Function.Bijective (piSuccMap 0 f) := by
  let A : PiSucc 0 x ≃ Pi1 X x := MulOpposite.opEquiv.trans (higherPiOneEquiv x).toEquiv
  let B : PiSucc 0 y ≃ Pi1 Y y := MulOpposite.opEquiv.trans (higherPiOneEquiv y).toEquiv
  have h : B ∘ piSuccMap 0 f = f.induced ∘ A := by
    funext z
    exact P202.Topology.higherPiOneNaturality X Y x y f (MulOpposite.op z)
  exact (B.bijective.of_comp_iff' _).mp (h.symm ▸ hf.comp A.bijective)

private lemma piSucc_comp {W X Y : TopCat.{u}} {w : W} {x : X} {y : Y}
    (n : ℕ) (f : BasedMap w x) (g : BasedMap x y) :
    piSuccMap n (g.comp f) = (piSuccMap n g).comp (piSuccMap n f) := by
  ext z
  induction z using Quotient.inductionOn with
  | _ a =>
    change Quotient.mk _ (cubeMap (g.comp f) a) = Quotient.mk _ (cubeMap g (cubeMap f a))
    rw [P202.Topology.cubeMap_comp]

private def universalProjection (Y : TopCat.{u}) [CWStructure Y] [ConnectedSpace Y]
    (y : Y) : C(UniversalCover y, Y) :=
  ⟨universalEndpoint y, P202.Topology.coveringContinuous _ _ _
    (KTheoryFoundations.Topology.universalCovering Y y).1⟩

set_option maxHeartbeats 400000 in
private lemma lift_homologyIso (X Y E : TopCat.{u}) [CWStructure X] [CWStructure Y]
    [ConnectedSpace X] [ConnectedSpace Y] [SimplyConnectedSpace E]
    (f : X ⟶ Y) (x : X) (p : C(E, Y)) (hp : Covering p) (e₀ : E) (he : p e₀ = f x)
    (hπ : Function.Bijective (⟨f.hom, rfl⟩ : BasedMap x (f x)).induced)
    (hH : ∀ n : ℤ, IsIso ((integralHomology n).map f))
    (hX : TrivialUniversalDeckAction x)
    (hY : ∀ (d : deck p) (n : ℤ),
      (integralHomology n).map (TopCat.ofHom ⟨d.val, d.val.continuous⟩ : E ⟶ E) = 𝟙 _) :
    let D := TopCat.of (CoverPullback f.hom p)
    ∀ n : ℤ, IsIso ((integralHomology n).map (TopCat.ofHom (pullbackLift f.hom p) : D ⟶ E)) := by
  letI : LocallyPathConnectedSpace Y := (KTheoryFoundations.Topology.cwCoveringConditions Y).1
  let y := f x
  let bp : BasedMap x y := ⟨f.hom, rfl⟩
  let p₀ : BasedMap e₀ y := ⟨p, he⟩
  obtain ⟨_, hdeck⟩ := KTheoryFoundations.Topology.universalDeck p hp y ⟨e₀, p₀.point⟩
  let M := TopCat.of (Space f.hom)
  let A : Set M := range (bottom f.hom)
  let E' := TopCat.of (CoverPullback (retract f.hom) p)
  let q : C(E', M) := pullbackProjection (retract f.hom) p
  let a : deck p →* deck q := pullbackDeck (retract f.hom) p
  have hq : IsRegular (Y := M) (E := E') q a :=
    pullback_regular (X := M) (retract f.hom) p ⟨hp, hdeck.2⟩
  let D := TopCat.of (CoverPullback f.hom p)
  let qX : C(D, X) := pullbackProjection f.hom p
  let L : D ⟶ E := TopCat.ofHom (pullbackLift f.hom p)
  let V : SpacePair.{u} := liftedPair (Y := M) (E := E') q A
  let B : SpacePair.{u} := downstairsPair (Y := M) A
  obtain ⟨_, _, _, hc, hr, _, _⟩ := KTheoryFoundations.Topology.liftedMappingCylinder bp p₀ hp hπ
  let j : D ≃ₜ V.sub :=
    homeomorphOntoSubspace (f := cylinderBottom f.hom p) hc.isEmbedding hr
  let j₀ : X ≃ₜ B.sub :=
    homeomorphOntoSubspace (f := bottom f.hom) (bottom_closedEmbedding f.hom).isEmbedding rfl
  let r : M ⟶ Y := TopCat.ofHom (retract f.hom)
  let r' : V.space ⟶ E := TopCat.ofHom (pullbackLift (retract f.hom) p)
  have hir (n : ℤ) : IsIso ((integralHomology n).map r) :=
    homotopyEquiv_homologyIso (X := M) (Y := Y) (retractEquivalence f.hom) n
  have hir' (n : ℤ) : IsIso ((integralHomology n).map r') :=
    homotopyEquiv_homologyIso (X := V.space) (Y := E) (pullbackCylinderEquiv f.hom p) n
  have hB : (ordinary ℤ ℤ B).Acyclic := (pair_acyclic_iff B).mpr (by
    intro n
    let H := integralHomology n
    have heq : (TopCat.isoOfHomeo (X := X) (Y := B.sub) j₀).hom ≫ B.inclusion ≫ r = f := by
      ext z
      exact retract_bottom f.hom z
    have hcomp : IsIso (H.map (TopCat.isoOfHomeo j₀).hom ≫ H.map B.inclusion ≫ H.map r) := by
      rw [← H.map_comp, ← H.map_comp, heq]
      exact hH n
    have := hir n
    have := IsIso.of_isIso_comp_left (H.map (TopCat.isoOfHomeo j₀).hom)
      (H.map B.inclusion ≫ H.map r)
    exact IsIso.of_isIso_comp_right (H.map B.inclusion) (H.map r))
  have habs (d : deck p) (n : ℤ) :
      (integralHomology n).map ((liftedPairAction q a A d).asHom.map) = 𝟙 _ := by
    have := hir' n
    exact homologyFixed_of_commutes r' _ (TopCat.ofHom ⟨d.val, d.val.continuous⟩)
      (by ext z; rfl) n (hY d n)
  have hF' : ∃ F : D ≃ₜ SubgroupCover x bp.induced.ker,
      ∀ z : D, SubgroupCover.endpoint bp.induced.ker (F z) = qX z := by
    obtain ⟨F, _, hF⟩ := KTheoryFoundations.Topology.pullbackClassification bp p₀ hp hπ.surjective
    exact ⟨F, hF⟩
  have hk : bp.induced.ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).mpr hπ.injective
  rw [hk] at hF'
  obtain ⟨F, hF⟩ := hF'
  have hsub (d : deck p) (n : ℤ) :
      (integralHomology n).map ((liftedPairAction q a A d).asHom.restrict) = 𝟙 _ := by
    let J := TopCat.isoOfHomeo (X := D) (Y := V.sub) j
    let dV : V.sub ⟶ V.sub := ((liftedPairAction q a A d).asHom.restrict)
    let dD : D ⟶ D :=
      TopCat.ofHom ⟨(pullbackDeck f.hom p d).val, (pullbackDeck f.hom p d).val.continuous⟩
    have hfwd : J.hom ≫ dV = dD ≫ J.hom := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      rfl
    have hback : dV ≫ J.inv = J.inv ≫ dD := by
      apply (cancel_epi J.hom).mp
      rw [← Category.assoc, hfwd, Category.assoc, J.hom_inv_id, Category.comp_id,
        J.hom_inv_id_assoc]
    exact homologyFixed_of_commutes J.inv dV dD hback n
      (universalDeck_conjugated qX F hF hX (pullbackDeck f.hom p d) n)
  have hV := (pair_acyclic_iff V).mp (cover_relative_acyclic q a hq A hB habs hsub)
  have hL (n : ℤ) : IsIso ((integralHomology n).map L) := by
    let H := integralHomology n
    have := hir' n
    have := hV n
    have heq : (TopCat.isoOfHomeo (X := D) (Y := V.sub) j).hom ≫ V.inclusion ≫ r' = L := by
      ext z
      rfl
    rw [← heq, H.map_comp, H.map_comp]
    infer_instance
  exact hL

set_option maxHeartbeats 650000 in
/-- A map of connected CW spaces inducing isomorphisms on fundamental groups
and integral homology is a weak equivalence if the universal-cover deck
actions on integral homology are trivial. -/
theorem coverHomologyComparison :
    CoverHomologyComparisonSpec.coverHomologyComparison.{u} := by
  intro X Y _ _ _ _ f x hπ hH hX hY
  letI : LocallyPathConnectedSpace X := (KTheoryFoundations.Topology.cwCoveringConditions X).1
  letI : LocallyPathConnectedSpace Y := (KTheoryFoundations.Topology.cwCoveringConditions Y).1
  letI : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  letI : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  let y := f x
  let bp : BasedMap x y := ⟨f.hom, rfl⟩
  let E := TopCat.of (UniversalCover y)
  obtain ⟨hp, hsE⟩ := KTheoryFoundations.Topology.universalCovering Y y
  letI : SimplyConnectedSpace E := hsE
  let p : C(E, Y) := universalProjection Y y
  let e₀ : E := universalPoint y
  let p₀ : BasedMap e₀ y := ⟨p, rfl⟩
  let D := TopCat.of (CoverPullback f.hom p)
  let qX : C(D, X) := pullbackProjection f.hom p
  let L : D ⟶ E := TopCat.ofHom (pullbackLift f.hom p)
  have hL : ∀ n : ℤ, IsIso ((integralHomology n).map L) :=
    lift_homologyIso X Y E f x p hp e₀ p₀.point hπ hH hX hY
  have := (KTheoryFoundations.Topology.liftedMappingCylinder bp p₀ hp hπ).2.2.1
  letI : SimplyConnectedSpace D := this
  letI : CWStructure D := CoverHomology.liftedCWStructure qX (KTheoryFoundations.Topology.coverPullback f.hom p hp)
  letI : CWStructure E := CoverHomology.liftedCWStructure p hp
  have hw := RelativeHurewicz.simplyConnectedHomologyWhitehead D E L hL
  refine ⟨piZero_bijective f.hom x, fun n z => ?_⟩
  cases n with
  | zero => exact piOne_bijective _ (bijective_induced_at f x hπ z)
  | succ n =>
    obtain ⟨e, he⟩ := hp.1 (f z)
    let w : D := ⟨(z, e), he⟩
    let p' : BasedMap e (f z) := ⟨p, he⟩
    let q' : BasedMap w z := ⟨qX, rfl⟩
    let l' : BasedMap w e := ⟨L.hom, rfl⟩
    let f' : BasedMap z (f z) := ⟨f.hom, rfl⟩
    have h1 := KTheoryFoundations.Topology.higherCovering p' (P202.Topology.covering_to_library hp) n
    have h2 := KTheoryFoundations.Topology.higherCovering q'
      (P202.Topology.covering_to_library (KTheoryFoundations.Topology.coverPullback f.hom p hp)) n
    have h3 := hw.2 (n + 1) w
    have hsq : p'.comp l' = f'.comp q' := by
      apply P202.Topology.pointedMap_ext
      exact ContinuousMap.ext (fun z => z.property)
    have heq : piSuccMap (n + 1) p' ∘ piSuccMap (n + 1) l' =
        piSuccMap (n + 1) f' ∘ piSuccMap (n + 1) q' := by
      have hleft := piSucc_comp (W := D) (X := E) (Y := Y) (n + 1) l' p'
      have hright := piSucc_comp (W := D) (X := X) (Y := Y) (n + 1) q' f'
      funext z'
      exact congrArg (fun k : PiSucc (n + 1) w →* PiSucc (n + 1) (f z) => k z')
        (hleft.symm.trans ((congrArg (piSuccMap (n + 1)) hsq).trans hright))
    exact (Function.Bijective.of_comp_iff _ h2).mp (heq ▸ h1.comp h3)

end Topology

end KTheoryFoundations.CoverHomologyComparison
