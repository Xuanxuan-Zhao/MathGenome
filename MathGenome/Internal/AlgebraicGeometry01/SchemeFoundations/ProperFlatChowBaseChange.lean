import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperFlatChowBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOnChow
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.Free

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry TensorProduct nonZeroDivisors

/-! Proper pushforward and pure-dimensional flat pullback in Cartesian squares
of schemes of finite type over a field (SUR-A08). -/

universe u

namespace SchemeFoundations.ProperFlatChowBaseChange

open ChowCycleSpecs
open _root_.Specs.SchemeFoundations.ProperFlatChowBaseChange
open SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open _root_.Specs.SchemeFoundations.FlatPullbackOnChow (quotientPull)
open _root_.Specs.SchemeFoundations.CartierRestrictionOfCycles (noetherianSource)

noncomputable section

set_option linter.style.haveILetI false

local instance (X : Scheme.{u}) [IsNoetherian X] (r : ℤ) : AddCommGroup (Chow X r) :=
  inferInstanceAs (AddCommGroup (Cycles X r ⧸ RationalEquivalence X r))

open private pointDim_closedImmersion pointDim_residue_trdeg
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private genericPointsIn_range range_inverseImageClosure
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
open private properPush_single pointDim_map_le pointDim_bound coheight_le_of_equal_dimension
  coheight_eq_zero_iff_generic from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow

/-- Any point supporting the flat pullback of a generator comes from a generic
point of its scheme-theoretic inverse image. -/
private theorem mem_support_flatPull_single {X Y : Scheme.{u}} [IsNoetherian X]
    (q : X ⟶ Y) [Flat q] {r : ℤ} {e : ℕ} (he : PureRelativeDimension q e)
    (x : CyclePoint Y r) {z : CyclePoint X (r + (e : ℤ))}
    (hz : z ∈ (flatPull q r e he (Finsupp.single x 1)).support) :
    ∃ w ∈ genericPoints (inverseImageClosure q x.1).subscheme,
      (inverseImageClosure q x.1).subschemeι w = z.1 := by
  classical
  rw [ChowCycleGroups.flatPullSingle, Finsupp.mem_support_iff] at hz
  let i := (inverseImageClosure q x.1).subschemeι
  have hmem : z.1 ∈ genericPointsIn (Set.range i) := by
    by_contra hn
    apply hz
    change (if z.1 ∈ genericPointsIn (closure (moduleSupport (closedModule i))) then
      ((Module.length _ (ModuleStalk (closedModule i) z.1)).toNat : ℤ) else 0) = 0
    rw [ChowCycleGroups.closedModuleSupport, i.isClosedEmbedding.isClosed_range.closure_eq,
      ite_eq_right hn]
  rw [genericPointsIn_range] at hmem
  exact hmem

/-- The dimension-drop case of proper and flat base change on a cycle generator. -/
theorem cycleBaseChange_dimensionDrop {k : Type u} [Field k] {X Y X' Y' : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) (g : Y' ⟶ Y) [IsProper f] [Flat g]
    [LocallyOfFiniteType g] [QuasiCompact g]
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (sq : IsPullback g' f' f g)
    (e : ℕ) (he : PureRelativeDimension g e) (he' : PureRelativeDimension g' e)
    (r : ℤ) (x : CyclePoint X r)
    (hdrop : pointDim (f x.1) < pointDim x.1) :
    letI : Flat g' := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
    letI : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
    letI := noetherianSource p
    letI := noetherianSource g
    letI := noetherianSource f'
    flatPull g r e he (properPush f r (Finsupp.single x 1)) =
      properPush f' (r + (e : ℤ)) (flatPull g' r e he' (Finsupp.single x 1)) := by
  classical
  letI : Flat g' := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  letI : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  letI := noetherianSource p
  letI := noetherianSource g
  letI := noetherianSource f'
  have hbad : ¬ HasDimension (pointDim (f x.1)) r := by
    intro h
    exact hdrop.ne (h.2.trans x.property.2.symm)
  rw [properPush_single, one_smul, pushGenerator, dite_eq_right hbad, map_zero]
  obtain ⟨n, hn, _⟩ := pointDim_residue_trdeg p (f x.1)
  change pointDim (f x.1) = _ at hn
  have hnr : n < r.toNat := by
    rw [hn, x.property.2] at hdrop
    exact_mod_cast hdrop
  let y : CyclePoint Y (n : ℤ) := ⟨f x.1, by simp [HasDimension, hn]⟩
  let i := (inverseImageClosure g y.1).subschemeι
  have hdim : topologicalKrullDim (inverseImageClosure g y.1).subscheme ≤
      ((n + e : ℕ) : WithBot ℕ∞) := by
    apply FlatCycleFunctoriality.dimension_le_of_generic
    intro w hw
    have H := (ChowCycleGroups.flatInverseImagePure p g e he (n : ℤ) y w hw).2
    simpa only [← Nat.cast_add, Int.toNat_natCast] using H.le
  symm
  rw [properPush, Finsupp.liftAddHom_apply, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨w, hw, heq⟩ := mem_support_flatPull_single g' he' x hz
  have hg' : g' z.1 = x.1 := by
    rw [← heq]
    exact FlatPullbackOnChow.inverseImageDominates g' x.1 w hw
  have hcomm : f (g' z.1) = g (f' z.1) := by
    simpa only [Scheme.Hom.comp_apply] using congrArg (fun a : X' ⟶ Y ↦ a z.1) sq.w
  have hrange : f' z.1 ∈ Set.range i := by
    change f' z.1 ∈ Set.range (inverseImageClosure g y.1).subschemeι
    rw [range_inverseImageClosure]
    exact subset_closure (hcomm.symm.trans (congrArg f hg'))
  obtain ⟨v, hv⟩ := hrange
  have hle : pointDim (f' z.1) ≤ ((n + e : ℕ) : WithBot ℕ∞) := by
    have hi : pointDim (i v) = pointDim v := pointDim_closedImmersion i v
    rw [← hv, hi]
    exact (pointDim_bound v).trans hdim
  have hfail : ¬ HasDimension (pointDim (f' z.1)) (r + (e : ℤ)) := by
    intro H
    rw [H.2] at hle
    have hne : (r + (e : ℤ)).toNat ≤ n + e := by exact_mod_cast hle
    have := x.property.1
    omega
  simp [pushGenerator, hfail]

private theorem finiteAlgebra_localizedMap_isLocal (A B : Type*) [CommRing A] [IsLocalRing A]
    [CommRing B] [IsArtinianRing B] [Algebra A B] [Module.Finite A B] (q : PrimeSpectrum B) :
    IsLocalHom (algebraMap A (Localization.AtPrime q.asIdeal)) := by
  let C := Localization.AtPrime q.asIdeal
  have hmax : q.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
  have hunder : (q.asIdeal.under A).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal q.asIdeal
  apply ((IsLocalRing.local_hom_TFAE (algebraMap A C)).out 5 1).mp
  rw [IsScalarTower.algebraMap_eq A B C,
    ← Ideal.comap_comap]
  change ((IsLocalRing.maximalIdeal C).under B).under A = _
  rw [IsLocalization.AtPrime.under_maximalIdeal C q.asIdeal]
  exact IsLocalRing.eq_maximalIdeal hunder

/-- The degree-weighted lengths of the local factors of a finite free algebra
over a local Artinian ring add up to its rank times the length of the base. -/
theorem finiteFree_weightedLength (A B : Type*) [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Free A B] :
    letI : IsArtinianRing B := IsArtinianRing.of_finite A B
    letI : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
    (∑ q : PrimeSpectrum B,
      let C := Localization.AtPrime q.asIdeal
      letI := finiteAlgebra_localizedMap_isLocal A B q
      Module.length C C * Module.length (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField C))
    = (Module.finrank A B : ℕ∞) * Module.length A A := by
  classical
  letI : IsArtinianRing B := IsArtinianRing.of_finite A B
  letI : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  calc
    _ = ∑ q : PrimeSpectrum B, Module.length A (Localization.AtPrime q.asIdeal) := by
      apply Finset.sum_congr rfl
      intro q _
      letI := finiteAlgebra_localizedMap_isLocal A B q
      exact (IsLocalRing.length_restrictScalars A (Localization.AtPrime q.asIdeal)
        (Localization.AtPrime q.asIdeal)).symm
    _ = Module.length A B := by
      rw [← Module.length_pi_of_fintype A]
      exact ((PrimeSpectrum.toPiLocalizationEquiv B).restrictScalars A).toLinearEquiv.length_eq.symm
    _ = _ := Module.length_of_free_of_finite A B

open private exists_generic_specializes from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
open private pointDim_lt_of_ne_generic residueDegree_preimmersion map_apply_eq_finsum
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private residueDegree_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private flat_generalizing from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

open private eq_of_generic_specializes mem_genericPoints_of_specializes residueFieldAlgebraIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

open Algebra.TensorProduct

private theorem isMin_comap_of_flat {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.Flat) (q : PrimeSpectrum B) (hq : IsMin q) :
    IsMin (q.comap f) := by
  letI := f.toAlgebra
  haveI : Module.Flat A B := hf
  have hg : GeneralizingMap (PrimeSpectrum.comap f) :=
    (Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap (R := A) (S := B)).mp inferInstance
  intro p hp
  obtain ⟨q', hq', heq⟩ := hg ((PrimeSpectrum.le_iff_specializes _ _).mp hp)
  have hqle := (PrimeSpectrum.le_iff_specializes _ _).mpr hq'
  rw [← heq, le_antisymm hqle (hq hqle)]

private theorem flat_includeRight_of_field (K L B : Type*) [Field K] [CommRing L]
    [Algebra K L] [CommRing B] [Algebra K B] :
    (includeRight : B →ₐ[K] L ⊗[K] B).Flat := by
  have hg : (includeLeft : B →ₐ[K] B ⊗[K] L).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have he : (Algebra.TensorProduct.comm K B L).toRingHom.Flat :=
    RingHom.Flat.of_bijective (Algebra.TensorProduct.comm K B L).bijective
  exact RingHom.Flat.comp hg he

/-- For an injection of domains over a field, minimal primes of the scalar
extension of the larger ring contract to zero if the scalar extension of the
smaller ring is still a domain. -/
theorem min_comap_tensor_of_domain {K L R B : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing R] [IsDomain R] [Algebra K R] [CommRing B] [IsDomain B] [Algebra K B]
    [IsDomain (L ⊗[K] R)] (g : R →ₐ[K] B) (hinj : Function.Injective g)
    (q : PrimeSpectrum (L ⊗[K] B)) (hq : IsMin q) :
    (q.comap (lTensor (S := K) L g).toRingHom).asIdeal = ⊥ := by
  let T := FractionRing B
  let j : B →ₐ[K] T := IsScalarTower.toAlgHom K B T
  let jL := lTensor (S := L) L j
  letI : Algebra (L ⊗[K] B) (L ⊗[K] T) := jL.toRingHom.toAlgebra
  letI : IsScalarTower L (L ⊗[K] B) (L ⊗[K] T) :=
    IsScalarTower.of_algebraMap_eq' (by ext l; exact (jL.commutes l).symm)
  let M := (B⁰).map (includeRight : B →ₐ[K] L ⊗[K] B)
  letI : IsLocalization M (L ⊗[K] T) :=
    IsLocalization.tensorProduct_tensorProduct_right K L (B⁰) T (by
      ext b
      change jL (1 ⊗ₜ[K] b) = 1 ⊗ₜ[K] (algebraMap B T b)
      simp [jL, j])
  have hqB : q.comap (includeRight : B →ₐ[K] L ⊗[K] B).toRingHom = ⊥ :=
    (isMin_comap_of_flat _ (flat_includeRight_of_field K L B) q hq).eq_of_le bot_le |>.symm
  have hdis : Disjoint (M : Set (L ⊗[K] B)) q.asIdeal := by
    rw [Set.disjoint_left]
    rintro _ ⟨b, hb, rfl⟩ h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hb)
      (show b ∈ (⊥ : PrimeSpectrum B).asIdeal from hqB ▸ h)
  have hmem : q ∈ Set.range (PrimeSpectrum.comap (algebraMap (L ⊗[K] B) (L ⊗[K] T))) := by
    rw [PrimeSpectrum.localization_comap_range (L ⊗[K] T) M]
    exact hdis
  obtain ⟨Q, hQ⟩ := hmem
  have hQmin : IsMin Q := by
    intro p hp
    let comap := PrimeSpectrum.comap (algebraMap (L ⊗[K] B) (L ⊗[K] T))
    have hle : comap p ≤ comap Q := Ideal.comap_mono hp
    have he : p = Q := (PrimeSpectrum.localization_comap_injective (L ⊗[K] T) M)
      (le_antisymm hle (hQ.symm ▸ hq (hQ ▸ hle)))
    exact he.ge
  let h := j.comp g
  have hflat : h.Flat := by
    letI : Algebra R T := h.toRingHom.toAlgebra
    letI : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective _ _).mpr
      ((IsFractionRing.injective B T).comp hinj)
    letI : Algebra (FractionRing R) T := FractionRing.liftAlgebra R T
    letI : IsScalarTower R (FractionRing R) T := FractionRing.isScalarTower_liftAlgebra R T
    letI : Module.Free (FractionRing R) T := Module.Free.of_divisionRing _ _
    letI : Module.Flat (FractionRing R) T := Module.Flat.of_free
    exact Module.Flat.trans R (FractionRing R) T
  have hfL : (lTensor (S := K) L h).Flat := RingHom.Flat.lTensor L hflat
  have hin : Q.comap (lTensor (S := K) L h).toRingHom = ⊥ :=
    (isMin_comap_of_flat _ hfL Q hQmin).eq_of_le bot_le |>.symm
  have heq : (lTensor (S := K) L h).toRingHom = jL.toRingHom.comp (lTensor (S := K) L g).toRingHom := by
    ext <;> simp [jL, h]
  rw [heq, PrimeSpectrum.comap_comp_apply, show jL.toRingHom =
    algebraMap (L ⊗[K] B) (L ⊗[K] T) from rfl, hQ] at hin
  exact congrArg PrimeSpectrum.asIdeal hin

private theorem ringKrullDim_of_integral_injective {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (hi : g.IsIntegral) (hj : Function.Injective g) :
    ringKrullDim S = ringKrullDim R := by
  algebraize [g]
  have contract : StrictMono (PrimeSpectrum.comap (algebraMap R S)) :=
    fun _ _ h ↦ Ideal.IsIntegral.under_lt_under h
  have liftChain (c : LTSeries (PrimeSpectrum R)) :
      (c.length : WithBot ℕ∞) ≤ ringKrullDim S := by
    obtain ⟨q, hq⟩ := hi.comap_surjective hj c.head
    letI : q.asIdeal.LiesOver c.head.asIdeal :=
      ⟨(congrArg PrimeSpectrum.asIdeal hq).symm⟩
    obtain ⟨d, hd, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp c q.asIdeal
    exact hd ▸ Order.LTSeries.length_le_krullDim d
  exact (Order.krullDim_le_of_strictMono _ contract).antisymm (iSup_le liftChain)

/-- Every component obtained by extending the ground field of an affine domain
has the dimension of the original domain. -/
theorem ringKrullDim_tensor_minimal_quotient {K L B : Type*}
    [Field K] [Field L] [Algebra K L] [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra.FiniteType K B] (q : PrimeSpectrum (L ⊗[K] B)) (hq : IsMin q) :
    ringKrullDim ((L ⊗[K] B) ⧸ q.asIdeal) = ringKrullDim B := by
  obtain ⟨n, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg K B
  let R := MvPolynomial (Fin n) K
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) K L
  letI : IsDomain (L ⊗[K] R) := e.injective.isDomain e.toRingHom
  let gL := lTensor (S := K) L g
  have hmin : q.asIdeal.comap gL.toRingHom = ⊥ :=
    min_comap_tensor_of_domain g hinj q hq
  let F := (Ideal.Quotient.mk q.asIdeal).comp gL.toRingHom
  have hF : Function.Injective F := by
    rw [RingHom.injective_iff_ker_eq_bot, show RingHom.ker F = q.asIdeal.comap gL.toRingHom by
      dsimp only [F]
      rw [← RingHom.comap_ker, Ideal.mk_ker], hmin]
  have Hfin : F.Finite := (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp
    (RingHom.Finite.tensorProductMap (AlgHom.Finite.id K L) hfin)
  rw [ringKrullDim_of_integral_injective F Hfin.to_isIntegral hF,
    ringKrullDim_of_integral_injective g.toRingHom hfin.to_isIntegral hinj]
  calc
    ringKrullDim (L ⊗[K] R) = ringKrullDim (MvPolynomial (Fin n) L) :=
      ringKrullDim_eq_of_ringEquiv e.toRingEquiv
    _ = ringKrullDim R := by
      simp [R, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
/-- A closed subscheme defined by a pulled-back ideal gives the pullback square
with the canonical induced map to the original closed subscheme. -/
private theorem idealComap_isPullback {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) :
    IsPullback (I.comap f).subschemeι
      ((I.comap f).subschemeMap I f (I.le_map_comap f)) f I.subschemeι := by
  apply isPullback_of_isClosedImmersion
  · exact ((I.comap f).subschemeMap_subschemeι I f (I.le_map_comap f)).symm
  · rw [I.ker_subschemeι, (I.comap f).ker_subschemeι]

/-- A morphism sends the reduced closure of a point into the reduced closure
of its image, with dense range in that reduced closure. -/
private theorem map_reducedClosureIdeal {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    (reducedClosureIdeal x).map f = reducedClosureIdeal (f x) := by
  unfold reducedClosureIdeal
  rw [Scheme.IdealSheafData.map_vanishingIdeal]
  congr 1
  ext1
  change closure (f '' closure ({x} : Set X)) = closure ({f x} : Set Y)
  rw [closure_image_closure f.continuous, Set.image_singleton]

/-- The morphism between two scheme-theoretic inverse images of reduced
closures is obtained by base change of the map between the closures. -/
theorem reducedClosure_baseChange {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    (sq : IsPullback g' f' f g) (x : X) :
    let I := reducedClosureIdeal x
    let J := reducedClosureIdeal (f x)
    let a := (I.comap g').subschemeMap I g' (I.le_map_comap g')
    let b := (J.comap g).subschemeMap J g (J.le_map_comap g)
    let h := I.subschemeMap J f (map_reducedClosureIdeal f x).symm.le
    ∃ h' : (I.comap g').subscheme ⟶ (J.comap g).subscheme,
      IsPullback a h' h b ∧ h' ≫ (J.comap g).subschemeι = (I.comap g').subschemeι ≫ f' := by
  dsimp only
  let I := reducedClosureIdeal x
  let J := reducedClosureIdeal (f x)
  let a := (I.comap g').subschemeMap I g' (I.le_map_comap g')
  let h := I.subschemeMap J f (map_reducedClosureIdeal f x).symm.le
  have hcomp : I.subschemeι ≫ f = h ≫ J.subschemeι :=
    (I.subschemeMap_subschemeι J f (map_reducedClosureIdeal f x).symm.le).symm
  have outer := (idealComap_isPullback I g').paste_horiz sq.flip
  rw [hcomp] at outer
  let right := idealComap_isPullback J g
  let h' := right.lift ((I.comap g').subschemeι ≫ f') (a ≫ h) (by
    rw [outer.w, Category.assoc])
  refine ⟨h', (outer.of_right' right).flip, ?_⟩
  apply right.lift_fst

/-- Extending the ground field preserves the dimensions of the closures of
generic points of a finite type scheme. -/
private def GenericDimensionOverFieldExtension : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] {T T' : Scheme.{u}}
    (p : T ⟶ Spec (.of K)) [LocallyOfFiniteType p] [QuasiCompact p]
    (a : T' ⟶ T) (p' : T' ⟶ Spec (.of L)),
    IsPullback a p' p (Spec.map (CommRingCat.ofHom (algebraMap K L))) →
    ∀ z ∈ genericPoints T', pointDim z = pointDim (a z)

private theorem pointDim_preimmersion {k : Type u} [Field k] {T U : Scheme.{u}}
    (p : T ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (i : U ⟶ T) [IsPreimmersion i] [LocallyOfFiniteType i] [QuasiCompact i]
    (z : U) : pointDim (i z) = pointDim z := by
  obtain ⟨a, ha, hta⟩ := pointDim_residue_trdeg p (i z)
  obtain ⟨b, hb, htb⟩ := pointDim_residue_trdeg (i ≫ p) z
  letI := SchemeFoundations.Specs.IntegralSchemeDimension.residueFieldAlgebra p (i z)
  letI := SchemeFoundations.Specs.IntegralSchemeDimension.residueFieldAlgebra (i ≫ p) z
  have h := (residueFieldAlgebraIso p i z).trdeg_eq
  rw [hta, htb] at h
  exact ha.trans (congrArg (fun n : ℕ ↦ (n : WithBot ℕ∞)) (Nat.cast_injective h) |>.trans hb.symm)

private theorem pointDim_Spec {B : CommRingCat.{u}} (q : PrimeSpectrum B) :
    pointDim (X := Spec B) q = ringKrullDim (B ⧸ q.asIdeal) := by
  change topologicalKrullDim (closure ({q} : Set (PrimeSpectrum B))) = _
  let f := Ideal.Quotient.mk q.asIdeal
  have h := PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ f Ideal.Quotient.mk_surjective
  have hr : Set.range (PrimeSpectrum.comap f) = closure ({q} : Set (PrimeSpectrum B)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      PrimeSpectrum.closure_singleton]
    change PrimeSpectrum.zeroLocus (RingHom.ker f : Set B) = _
    rw [Ideal.mk_ker]
  rw [← hr]
  exact (h.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _).symm.trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)

private theorem isMin_Spec_of_genericPoint {B : CommRingCat.{u}} (q : PrimeSpectrum B)
    (hq : q ∈ genericPoints (Spec B)) : IsMin q := by
  intro r hr
  have hs : r ⤳ q := (PrimeSpectrum.le_iff_specializes _ _).mp hr
  have he : (r : Spec B) = q := eq_of_generic_specializes (T := Spec B) hq hs
  exact (show r = q from he).ge

/-- Component dimensions after extending the ground field of an integral
affine scheme. -/
private theorem genericDimensionOverFieldExtension_affine (K L : Type u)
    [Field K] [Field L] [Algebra K L] (B : CommRingCat.{u}) [IsDomain B]
    (p : Spec B ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    {T' : Scheme.{u}} (a : T' ⟶ Spec B) (p' : T' ⟶ Spec (.of L))
    (sq : IsPullback a p' p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (z : T') (hz : z ∈ genericPoints T') :
    pointDim z = pointDim (a z) := by
  obtain ⟨φ, rfl : Spec.map φ = p⟩ := Spec.homEquiv.symm.surjective p
  have hFT : RingHom.FiniteType φ.hom := HasRingHomProperty.Spec_iff.mp ‹_›
  letI : Algebra K B := φ.hom.toAlgebra
  letI : Algebra.FiniteType K B := hFT
  let pB := Spec.map (CommRingCat.ofHom (algebraMap K B))
  let pL := Spec.map (CommRingCat.ofHom (algebraMap K L))
  change IsPullback a p' pB pL at sq
  let E := (pullbackSpecIso K L B).inv ≫ (pullbackSymmetry pL pB).hom ≫ sq.isoPullback.inv
  have hE : E ≫ a = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      B →ₐ[K] L ⊗[K] B).toRingHom) := by
    simp [E]
    exact pullbackSpecIso_inv_snd K L B
  obtain ⟨q, hqz⟩ := (Scheme.homeoOfIso (asIso E)).surjective z
  change E q = z at hqz
  subst z
  have hq : q ∈ genericPoints (Spec (.of (L ⊗[K] B))) := by
    have h := FlatCycleFunctoriality.genericMapsToGeneric (inv E) (flat_generalizing (inv E)) _ hz
    have hq : inv E (E q) = q := by simp [← Scheme.Hom.comp_apply]
    exact hq ▸ h
  rw [show pointDim (E q) = pointDim q from pointDim_closedImmersion E q,
    ← Scheme.Hom.comp_apply, hE]
  have he₁ : pointDim q = ringKrullDim ((L ⊗[K] B) ⧸ q.asIdeal) :=
    pointDim_Spec (B := .of (L ⊗[K] B)) q
  have he₂ : pointDim ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      B →ₐ[K] L ⊗[K] B).toRingHom)) q) =
      ringKrullDim (B ⧸ (PrimeSpectrum.comap
        (Algebra.TensorProduct.includeRight : B →ₐ[K] L ⊗[K] B).toRingHom q).asIdeal) :=
    pointDim_Spec (B := B) _
  rw [he₁, he₂]
  have hmin := isMin_Spec_of_genericPoint q hq
  have H := ringKrullDim_tensor_minimal_quotient q hmin
  have Hbot : (PrimeSpectrum.comap
      (Algebra.TensorProduct.includeRight : B →ₐ[K] L ⊗[K] B).toRingHom q).asIdeal = ⊥ :=
    congrArg PrimeSpectrum.asIdeal
      ((isMin_comap_of_flat _ (flat_includeRight_of_field K L B) q hmin).eq_of_le bot_le).symm
  change ringKrullDim ((L ⊗[K] B) ⧸ q.asIdeal) =
    ringKrullDim (B ⧸ (PrimeSpectrum.comap
      (Algebra.TensorProduct.includeRight : B →ₐ[K] L ⊗[K] B).toRingHom q).asIdeal)
  rw [Hbot, H]
  exact (RingEquiv.quotientBot B).ringKrullDim.symm

private theorem genericDimensionOverFieldExtension_integral (K L : Type u)
    [Field K] [Field L] [Algebra K L] {T T' : Scheme.{u}} [IsIntegral T]
    (p : T ⟶ Spec (.of K)) [LocallyOfFiniteType p] [QuasiCompact p]
    (a : T' ⟶ T) (p' : T' ⟶ Spec (.of L))
    (sq : IsPullback a p' p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (z : T') (hz : z ∈ genericPoints T') : pointDim z = pointDim (a z) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap K L))
  letI : LocallyOfFiniteType p' := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq inferInstance
  letI : QuasiCompact p' := MorphismProperty.of_isPullback (P := @QuasiCompact) sq inferInstance
  obtain ⟨U, hU, hmem, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (a z))
  let j := hU.fromSpec
  letI : IsLocallyNoetherian (Spec (T.presheaf.obj ⟨U⟩)) :=
    LocallyOfFiniteType.isLocallyNoetherian (j ≫ p)
  letI : IsNoetherian (Spec (T.presheaf.obj ⟨U⟩)) := ⟨⟩
  letI : QuasiCompact j := inferInstance
  let j' := pullback.fst a j
  letI : QuasiCompact j' := inferInstanceAs (QuasiCompact (pullback.fst a j))
  let b := pullback.snd a j
  have hj : a z ∈ Set.range j := by simpa [j, hU.range_fromSpec] using hmem
  have hj' : z ∈ Set.range j' := by
    change z ∈ Set.range (pullback.fst a j)
    rw [AlgebraicGeometry.Scheme.Pullback.range_fst]
    exact hj
  obtain ⟨w, hw⟩ := hj'
  haveI : Nonempty (Spec (T.presheaf.obj ⟨U⟩)) := ⟨b w⟩
  haveI : IsDomain (T.presheaf.obj ⟨U⟩) :=
    (AlgebraicGeometry.affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion j)
  have hwgen : w ∈ genericPoints (pullback a j : Scheme.{u}) := by
    apply mem_genericPoints_of_specializes
    intro v hv
    exact j'.isEmbedding.injective (eq_of_generic_specializes (hw.symm ▸ hz) (hv.map j'.continuous))
  have H := genericDimensionOverFieldExtension_affine K L _ (j ≫ p) b (j' ≫ p')
    ((IsPullback.of_hasPullback a j).flip.paste_vert sq) w hwgen
  have heq : a z = j (b w) := by
    rw [← hw, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  have hw' := pointDim_preimmersion p' j' w
  rw [hw] at hw'
  exact hw'.trans (H.trans
    ((pointDim_preimmersion p j (b w)).symm.trans
      (congrArg (fun x : T ↦ pointDim x) heq).symm))

private theorem genericDimensionOverFieldExtension : GenericDimensionOverFieldExtension.{u} := by
  intro K L _ _ _ T T' p _ _ a p' sq z hz
  let I := reducedClosureIdeal (a z)
  let C := I.subscheme
  let C' := (I.comap a).subscheme
  let j := I.subschemeι
  let j' := (I.comap a).subschemeι
  let b := (I.comap a).subschemeMap I a (I.le_map_comap a)
  haveI : IsIntegral C := ChowCycleGroups.reducedClosureIntegral (a z)
  have hj' : z ∈ Set.range j' := by
    change z ∈ Set.range (inverseImageClosure a (a z)).subschemeι
    rw [range_inverseImageClosure]
    exact subset_closure rfl
  obtain ⟨w, hw⟩ := hj'
  have hwgen : w ∈ genericPoints C' := by
    apply mem_genericPoints_of_specializes
    intro v hv
    exact j'.isEmbedding.injective (eq_of_generic_specializes (hw.symm ▸ hz) (hv.map j'.continuous))
  have H := genericDimensionOverFieldExtension_integral K L (j ≫ p) b (j' ≫ p')
    ((idealComap_isPullback I a).flip.paste_vert sq) w hwgen
  have heq : a z = j (b w) := by
    rw [← hw, ← Scheme.Hom.comp_apply, (idealComap_isPullback I a).w, Scheme.Hom.comp_apply]
  exact (hw ▸ (show pointDim (j' w) = pointDim w from pointDim_closedImmersion j' w)).trans
    (H.trans ((show pointDim (j (b w)) = pointDim (b w) from pointDim_closedImmersion j _).symm.trans
      (congrArg (fun x : T ↦ pointDim x) heq).symm))

private theorem pureRelativeDimension_baseChange {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} [LocallyOfFiniteType f] [QuasiCompact f]
    {g : Y' ⟶ Y} {a : X' ⟶ X} {f' : X' ⟶ Y'}
    (sq : IsPullback a f' f g) (e : ℕ) (he : PureRelativeDimension f e) :
    PureRelativeDimension f' e := by
  intro y z hz
  let p := f.fiberToSpecResidueField (g y)
  let p' := f'.fiberToSpecResidueField y
  let i := Spec.map (g.residueFieldMap y)
  let K := Y.residueField (g y)
  let L := Y'.residueField y
  letI : Algebra K L := (g.residueFieldMap y).hom.toAlgebra
  let a' := pullback.map f' (Y'.fromSpecResidueField y) f
    (Y.fromSpecResidueField (g y)) a (Spec.map (g.residueFieldMap y)) g sq.w.symm (by simp)
  have sq' : IsPullback a' p' p i := isPullback_fiberToSpecResidueField_of_isPullback sq y
  letI : LocallyOfFiniteType p := inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  letI : QuasiCompact p := inferInstanceAs (QuasiCompact (pullback.snd _ _))
  have hf : Flat i := by
    apply HasRingHomProperty.Spec_iff.mpr
    exact inferInstanceAs (Module.Flat K L)
  letI : Flat a' := MorphismProperty.of_isPullback (P := @Flat) sq'.flip hf
  have hgen := FlatCycleFunctoriality.genericMapsToGeneric a' (flat_generalizing a') z hz
  have hd := genericDimensionOverFieldExtension (K : Type u) (L : Type u) p a' p' sq' z hz
  exact hd.trans (he (g y) _ hgen)

open private flat_fromSpecStalk branchesEquivFiber branchStalkIsomorphism
  branch_residueDegree residueFinrank_eq_inertiaDeg from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private selfLength_eq_of_ringEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackLocalLengths
open SchemeFoundations.DivisorOrderSpecs (Branches)
open private genericRingFiniteLength from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatCycleFunctoriality

/-- The scheme-theoretic generic fibre of a proper dominant map of integral
schemes of equal dimension is the spectrum of the source function field. -/
theorem genericFiber_isPullback {k : Type u} [Field k] {V W : Scheme.{u}}
    [IsIntegral V] [IsIntegral W]
    (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : V ⟶ W) [IsProper f] [IsDominant f]
    (hd : topologicalKrullDim V = topologicalKrullDim W) :
    let x := genericPoint V
    IsPullback (V.fromSpecResidueField x) (Spec.map (f.residueFieldMap x))
      f (W.fromSpecResidueField (f x)) := by
  dsimp only
  let x := genericPoint V
  let q := f.asFiberHom x
  let i := f.fiberι (f x)
  letI := noetherianSource p
  letI := noetherianSource f
  have hpoint (z : f.fiber (f x)) : i z = x := by
    have hz : f (i z) = f x := by
      have hs : i z ∈ Set.range i := ⟨z, rfl⟩
      rwa [Scheme.Hom.range_fiberι] at hs
    have h := coheight_le_of_equal_dimension p f hd (i z)
    have hc : Order.coheight (f x) = 0 :=
      (coheight_eq_zero_iff_generic W _).mpr (SchemeFoundations.Specs.IntegralCurves.map_genericPoint f)
    rw [hz] at h
    exact (coheight_eq_zero_iff_generic V _).mp (le_antisymm (h.trans_eq hc) bot_le)
  have hrs : IsIso (V.residue x) := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(V.residue x).hom.injective, V.residue_surjective x⟩
  letI : Flat (V.fromSpecStalk x) := flat_fromSpecStalk V x
  have H : Flat (V.fromSpecResidueField x) := by
    unfold Scheme.fromSpecResidueField
    infer_instance
  letI : Flat q := MorphismProperty.of_isPullback (P := @Flat)
    (IsPullback.of_vert_isIso_mono (snd := 𝟙 _) (f := i)
      ⟨by simp [q, i]⟩).flip H
  letI : QuasiCompact q := ⟨fun _ _ _ ↦ (Set.toFinite _).isCompact⟩
  let z₀ : Spec (V.residueField x) := IsLocalRing.closedPoint (V.residueField x)
  letI : Surjective q := ⟨fun z ↦
    ⟨z₀, i.isEmbedding.injective ((hpoint (q z₀)).trans (hpoint z).symm)⟩⟩
  letI : IsIso q := Flat.isIso_of_surjective_of_mono q
  let e : Spec (V.residueField x) ≅ f.fiber (f x) := asIso q
  exact IsPullback.of_iso_pullback ⟨by simp⟩ e
    (f.asFiberHom_fiberι x) (f.asFiberHom_fiberToSpecResidueField x)

/-- Over a point of the new base lying over the generic point, the pullback
to the local spectrum is the tensor product of its local ring with the
function field of the original source. -/
private theorem tensorStalkModel {k : Type u} [Field k] {V W V' W' : Scheme.{u}}
    [IsIntegral V] [IsIntegral W]
    (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    {f : V ⟶ W} [IsProper f] [IsDominant f] {b : W' ⟶ W} {a : V' ⟶ V} {f' : V' ⟶ W'}
    (sq : IsPullback a f' f b) (hd : topologicalKrullDim V = topologicalKrullDim W)
    (w : W') (hw : b w = f (genericPoint V)) :
    let K := W.residueField (f (genericPoint V))
    let L := V.residueField (genericPoint V)
    let A := W'.presheaf.stalk w
    letI : Algebra K L := (f.residueFieldMap (genericPoint V)).hom.toAlgebra
    ∃ algebra : Algebra K A,
      letI := algebra
      ∃ i : Spec (.of (A ⊗[K] L)) ⟶ V',
        IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[K] L))))
          f' (W'.fromSpecStalk w) := by
  dsimp only
  let x := genericPoint V
  let K := W.residueField (f x)
  let L := V.residueField x
  let A := W'.presheaf.stalk w
  letI : Algebra K L := (f.residueFieldMap x).hom.toAlgebra
  haveI : IsIso (W.residue (f x)) := by
    have hgen : f x = genericPoint W := SchemeFoundations.Specs.IntegralCurves.map_genericPoint f
    rw [hgen]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(W.residue (genericPoint W)).hom.injective, W.residue_surjective _⟩
  let c := W.presheaf.stalkCongr (Inseparable.of_eq hw)
  let φ : K ⟶ A := inv (W.residue (f x)) ≫ c.inv ≫ b.stalkMap w
  letI : Algebra K A := φ.hom.toAlgebra
  refine ⟨inferInstance, ?_⟩
  have hφ : Spec.map φ ≫ W.fromSpecResidueField (f x) = W'.fromSpecStalk w ≫ b := by
    unfold Scheme.fromSpecResidueField
    rw [← Spec.map_comp_assoc, show W.residue (f x) ≫ φ = c.inv ≫ b.stalkMap w by simp [φ],
      Spec.map_comp, Category.assoc]
    have H : Spec.map c.inv ≫ W.fromSpecStalk (f x) = W.fromSpecStalk (b w) := by
      have H (t : W) (ht : b w = t) :
          Spec.map (W.presheaf.stalkCongr (Inseparable.of_eq ht)).inv ≫ W.fromSpecStalk t =
            W.fromSpecStalk (b w) := by
        subst t
        simp
      exact H _ hw
    rw [H, Scheme.SpecMap_stalkMap_fromSpecStalk]
  let lower := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct (K : Type u) (A : Type u) (L : Type u)).flip
  have upper := genericFiber_isPullback p f hd
  have outer := lower.paste_horiz upper
  change IsPullback _ _ f (Spec.map φ ≫ W.fromSpecResidueField (f x)) at outer
  rw [hφ] at outer
  have left := outer.of_right' sq
  exact ⟨_, left⟩

/-- The degree-weighted sum in a finite free local model gives the coefficient
of proper pushforward at the point, using the actual stalk lengths. -/
private theorem weightedStalkLengths_of_model {V W : Scheme.{u}}
    (f : V ⟶ W) (w : W) {B : Type u} [CommRing B]
    [Algebra (W.presheaf.stalk w) B] [Module.Finite (W.presheaf.stalk w) B]
    [Module.Free (W.presheaf.stalk w) B] [IsArtinianRing (W.presheaf.stalk w)]
    (i : Spec (CommRingCat.of B) ⟶ V)
    (sq : IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap (W.presheaf.stalk w) B)))
      f (W.fromSpecStalk w)) :
    (∑ᶠ z : {z : V // f z = w}, (f.residueDegree z.1 : ℤ) *
      (Module.length (V.presheaf.stalk z.1) (V.presheaf.stalk z.1)).toNat) =
        (Module.finrank (W.presheaf.stalk w) B : ℤ) *
          (Module.length (W.presheaf.stalk w) (W.presheaf.stalk w)).toNat := by
  classical
  let A := W.presheaf.stalk w
  letI : IsArtinianRing B := IsArtinianRing.of_finite A B
  letI : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  let equiv : PrimeSpectrum B ≃ Branches A B := by
    refine Equiv.ofBijective (fun q ↦ ⟨q.asIdeal, ?_⟩) ?_
    · have hmax : q.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
      have h : (q.asIdeal.under A).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal q.asIdeal
      exact ⟨hmax.isPrime, ⟨(IsLocalRing.eq_maximalIdeal h).symm⟩⟩
    · exact ⟨fun _ _ h ↦ PrimeSpectrum.ext (congrArg Subtype.val h),
        fun q ↦ ⟨⟨q.1, q.2.1⟩, Subtype.ext rfl⟩⟩
  let e := equiv.trans (branchesEquivFiber f w i sq)
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
  have hw := finiteFree_weightedLength A B
  have hfinite (q : PrimeSpectrum B) :
      let D := Localization.AtPrime q.asIdeal
      letI := finiteAlgebra_localizedMap_isLocal A B q
      Module.Finite (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField D) := by
    let D := Localization.AtPrime q.asIdeal
    letI := finiteAlgebra_localizedMap_isLocal A B q
    have hD : Module.Finite A D :=
      Module.Finite.of_surjective (Algebra.algHom A B D).toLinearMap
        (IsArtinianRing.localization_surjective q.asIdeal.primeCompl D)
    have hE : Module.Finite A (IsLocalRing.ResidueField D) :=
      Module.Finite.of_surjective (Algebra.algHom A D (IsLocalRing.ResidueField D)).toLinearMap
        (IsLocalRing.residue_surjective (R := D))
    exact Module.Finite.of_restrictScalars_finite A _ _
  have ht (q : PrimeSpectrum B) :
      let D := Localization.AtPrime q.asIdeal
      letI := finiteAlgebra_localizedMap_isLocal A B q
      Module.length D D *
        Module.length (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField D) ≠ ⊤ := by
    let D := Localization.AtPrime q.asIdeal
    letI := finiteAlgebra_localizedMap_isLocal A B q
    change Module.length D D * Module.length (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField D) ≠ ⊤
    rw [← IsLocalRing.length_restrictScalars A D D]
    have hD : Module.Finite A D :=
      Module.Finite.of_surjective (Algebra.algHom A B D).toLinearMap
        (IsArtinianRing.localization_surjective q.asIdeal.primeCompl D)
    exact Module.length_ne_top
  have hn := congrArg ENat.toNat hw
  rw [ENat.toNat_sum (fun q _ ↦ ht q), ENat.toNat_mul] at hn
  simp only [ENat.toNat_natCast, ENat.toNat_mul] at hn
  have hh := congrArg (fun n : ℕ ↦ (n : ℤ)) hn
  push_cast at hh
  rw [← hh]
  apply Finset.sum_congr rfl
  intro q _
  let D := Localization.AtPrime q.asIdeal
  letI := finiteAlgebra_localizedMap_isLocal A B q
  haveI := hfinite q
  obtain ⟨stalkIso, _⟩ := branchStalkIsomorphism f w i sq (equiv q)
  have hl := selfLength_eq_of_ringEquiv stalkIso.commRingCatIsoToRingEquiv
  have hd := branch_residueDegree f w i sq (equiv q)
  obtain ⟨hloc, hdeg⟩ := residueFinrank_eq_inertiaDeg (equiv q)
  change f.residueDegree (e q).val = q.asIdeal.inertiaDeg A at hd
  change Module.length (V.presheaf.stalk (e q).val) (V.presheaf.stalk (e q).val) =
    Module.length D D at hl
  have hdeg' : Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField D) =
      q.asIdeal.inertiaDeg A := by
    let u : A →+* D := (algebraMap B D).comp (algebraMap A B)
    letI : IsLocalHom u := hloc
    let φ := IsLocalRing.ResidueField.map u
    let alg : Algebra (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField D) := inferInstance
    have heq : alg = φ.toAlgebra := by
      apply Algebra.algebra_ext
      intro x
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
      change algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField D)
        (IsLocalRing.residue A a) = φ (IsLocalRing.residue A a)
      rw [IsLocalRing.ResidueField.algebraMap_residue, IsLocalRing.ResidueField.map_residue]
      exact congrArg (IsLocalRing.residue D) (IsScalarTower.algebraMap_apply A B D a)
    change @Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField D) _ _
      alg.toModule = _
    rw [heq]
    exact hdeg
  rw [hl, hd, Module.length_eq_finrank, hdeg']
  exact mul_comm _ _

private theorem weightedStalkLengths_equalDimension {k : Type u} [Field k]
    {V W V' W' : Scheme.{u}} [IsIntegral V] [IsIntegral W] [IsLocallyNoetherian W']
    (p : W ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    {f : V ⟶ W} [IsProper f] [IsDominant f] {b : W' ⟶ W} {a : V' ⟶ V} {f' : V' ⟶ W'}
    (sq : IsPullback a f' f b) (hd : topologicalKrullDim V = topologicalKrullDim W)
    (w : W') (hw : b w = f (genericPoint V)) (hgen : w ∈ genericPoints W') :
    (∑ᶠ z : {z : V' // f' z = w}, (f'.residueDegree z.1 : ℤ) *
      (Module.length (V'.presheaf.stalk z.1) (V'.presheaf.stalk z.1)).toNat) =
        (f.residueDegree (genericPoint V) : ℤ) *
          (Module.length (W'.presheaf.stalk w) (W'.presheaf.stalk w)).toNat ∧
      ∀ z : V', f' z = w → z ∈ genericPoints V' := by
  classical
  let x := genericPoint V
  let K := W.residueField (f x)
  let L := V.residueField x
  let A := W'.presheaf.stalk w
  letI : Algebra K L := (f.residueFieldMap x).hom.toAlgebra
  let q := Spec.map (f.residueFieldMap x)
  letI : IsProper q :=
    MorphismProperty.of_isPullback (P := @IsProper) (genericFiber_isPullback p f hd) inferInstance
  have hq : IsFinite q := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  letI : Module.Finite K L := (IsFinite.SpecMap_iff _).mp hq
  obtain ⟨alg, i, hi⟩ := tensorStalkModel p sq hd w hw
  letI : Algebra K A := alg
  let B := A ⊗[K] L
  have hA := genericRingFiniteLength w hgen
  letI : IsArtinianRing A := (isFiniteLength_iff_isNoetherian_isArtinian.mp hA).2
  letI : IsArtinianRing B := IsArtinianRing.of_finite A B
  constructor
  · rw [weightedStalkLengths_of_model f' w i hi, Module.finrank_baseChange]
    rfl
  · intro z hz
    have hzrange : z ∈ Set.range (pullback.fst f' (W'.fromSpecStalk w)) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨IsLocalRing.closedPoint A, Scheme.fromSpecStalk_closedPoint.trans hz.symm⟩
    have hrange : Set.range i = Set.range (pullback.fst f' (W'.fromSpecStalk w)) := by
      rw [← hi.isoPullback_hom_fst]
      change Set.range (pullback.fst f' (W'.fromSpecStalk w) ∘ hi.isoPullback.hom) = _
      exact hi.isoPullback.hom.surjective.range_comp _
    obtain ⟨q, rfl⟩ := hrange.symm ▸ hzrange
    letI : Flat (W'.fromSpecStalk w) := flat_fromSpecStalk W' w
    letI : Flat i := MorphismProperty.of_isPullback (P := @Flat) hi.flip inferInstance
    apply FlatCycleFunctoriality.genericMapsToGeneric i (flat_generalizing i)
    apply mem_genericPoints_of_specializes
    intro q' hs
    let P : PrimeSpectrum B := q
    let P' : PrimeSpectrum B := q'
    have H : P'.asIdeal ≤ P.asIdeal := (PrimeSpectrum.le_iff_specializes P' P).mpr hs
    have hP' : P'.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
    exact PrimeSpectrum.ext (hP'.eq_of_le P.isPrime.ne_top H)

private theorem reducedClosure_genericPoint {T : Scheme.{u}} (x : T) :
    letI : IsIntegral (reducedClosure x) := ChowCycleGroups.reducedClosureIntegral x
    reducedClosureι x (genericPoint (reducedClosure x)) = x := by
  letI : IsIntegral (reducedClosure x) := ChowCycleGroups.reducedClosureIntegral x
  let i := reducedClosureι x
  have H : IsGenericPoint (i (genericPoint (reducedClosure x))) (closure ({x} : Set T)) := by
    change closure ({i (genericPoint (reducedClosure x))} : Set T) = _
    rw [← Set.image_singleton, i.isClosedEmbedding.closure_image_eq,
      genericPoint_closure, Set.image_univ]
    exact (reducedClosureIdeal x).range_subschemeι.trans
      (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  exact H.eq rfl

private theorem pointDim_lt_of_specializes {k : Type u} [Field k] {T : Scheme.{u}}
    (p : T ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    {v w : T} (hs : v ⤳ w) (hne : w ≠ v) : pointDim w < pointDim v := by
  letI : IsIntegral (reducedClosure v) := ChowCycleGroups.reducedClosureIntegral v
  let j := reducedClosureι v
  have hmem : w ∈ Set.range j := by
    rw [show Set.range j = closure ({v} : Set T) from
      (reducedClosureIdeal v).range_subschemeι.trans
        (Scheme.IdealSheafData.coe_support_vanishingIdeal _)]
    exact specializes_iff_mem_closure.mp hs
  obtain ⟨z, hz⟩ := hmem
  have hne' : z ≠ genericPoint (reducedClosure v) := by
    intro H
    exact hne (hz.symm.trans ((congrArg j H).trans (reducedClosure_genericPoint v)))
  obtain ⟨n, hn, _⟩ := IntegralSchemeDimension.dimension k (reducedClosure v) (j ≫ p)
  have hlt := pointDim_lt_of_ne_generic (j ≫ p) n hn z hne'
  have hw : pointDim w = pointDim z := hz ▸ pointDim_closedImmersion j z
  rw [hw, ← ChowCycleGroups.reducedClosureDimension v, hn]
  exact hlt

private theorem generic_of_pure_pointDim {k : Type u} [Field k] {T : Scheme.{u}}
    (p : T ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] {n : WithBot ℕ∞}
    (hpure : ∀ v ∈ genericPoints T, pointDim v = n) {w : T} (hw : pointDim w = n) :
    w ∈ genericPoints T := by
  obtain ⟨v, hv, hs⟩ := exists_generic_specializes w
  by_cases he : w = v
  · exact he.symm ▸ hv
  · have hlt := pointDim_lt_of_specializes p hs he
    rw [hw, hpure v hv] at hlt
    exact False.elim (lt_irrefl _ hlt)

private theorem toCycle_flatPull_nonzero {X Y : Scheme.{u}} [IsNoetherian X]
    (f : X ⟶ Y) [Flat f] (e : ℕ) (he : PureRelativeDimension f e) {r : ℤ}
    (x : CyclePoint Y r) (y : X) (hy : toCycle (flatPull f r e he (Finsupp.single x 1)) y ≠ 0) :
    ∃ w ∈ genericPoints (inverseImageClosure f x.1).subscheme,
      (inverseImageClosure f x.1).subschemeι w = y := by
  classical
  have hd : HasDimension (pointDim y) (r + (e : ℤ)) := by
    by_contra h
    exact hy (toCycle_apply_of_not_dim _ _ h)
  rw [show y = (⟨y, hd⟩ : CyclePoint X (r + (e : ℤ))).1 from rfl, toCycle_apply_of_dim] at hy
  exact mem_support_flatPull_single f he x (Finsupp.mem_support_iff.mpr hy)

private theorem toCycle_flatPull_length {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e) {r : ℤ} (x : CyclePoint Y r)
    (z : (inverseImageClosure f x.1).subscheme)
    (hz : z ∈ genericPoints (inverseImageClosure f x.1).subscheme) :
    letI := noetherianSource p
    letI := noetherianSource f
    toCycle (flatPull f r e he (Finsupp.single x 1)) ((inverseImageClosure f x.1).subschemeι z) =
      ((Module.length ((inverseImageClosure f x.1).subscheme.presheaf.stalk z)
        ((inverseImageClosure f x.1).subscheme.presheaf.stalk z)).toNat : ℤ) := by
  letI := noetherianSource p
  letI := noetherianSource f
  exact (toCycle_apply_of_dim _ ⟨_, (FlatPullbackOnChow.inverseImageMultiplicity p f e he r x z hz).2.1⟩)
    |>.trans (FlatPullbackOnChow.inverseImageMultiplicity p f e he r x z hz).2.2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem cycleBaseChange_sameDimension {k : Type u} [Field k] {X Y X' Y' : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) (g : Y' ⟶ Y) [IsProper f] [Flat g]
    [LocallyOfFiniteType g] [QuasiCompact g]
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (sq : IsPullback g' f' f g)
    (e : ℕ) (he : PureRelativeDimension g e) (he' : PureRelativeDimension g' e)
    (r : ℤ) (x : CyclePoint X r) (hxd : pointDim (f x.1) = pointDim x.1) :
    letI : Flat g' := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
    letI : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
    letI := noetherianSource p
    letI := noetherianSource g
    letI := noetherianSource f'
    flatPull g r e he (properPush f r (Finsupp.single x 1)) =
      properPush f' (r + (e : ℤ)) (flatPull g' r e he' (Finsupp.single x 1)) := by
  classical
  letI : Flat g' := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  letI : LocallyOfFiniteType g' := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq.flip inferInstance
  letI : QuasiCompact g' := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  letI : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  letI := noetherianSource p
  letI := noetherianSource f
  letI := noetherianSource g
  letI := noetherianSource f'
  let y : CyclePoint Y r := ⟨f x.1, x.property.1, hxd.trans x.property.2⟩
  let I := reducedClosureIdeal x.1
  let J := reducedClosureIdeal y.1
  let V := I.subscheme
  let W := J.subscheme
  let V' := (I.comap g').subscheme
  let W' := (J.comap g).subscheme
  let i := I.subschemeι
  let j := J.subschemeι
  let i' := (I.comap g').subschemeι
  let j' := (J.comap g).subschemeι
  let a := (I.comap g').subschemeMap I g' (I.le_map_comap g')
  let b := (J.comap g).subschemeMap J g (J.le_map_comap g)
  let h := I.subschemeMap J f (map_reducedClosureIdeal f x.1).symm.le
  have hcomp : h ≫ j = i ≫ f :=
    I.subschemeMap_subschemeι J f (map_reducedClosureIdeal f x.1).symm.le
  obtain ⟨h', hs, hs'⟩ := reducedClosure_baseChange sq x.1
  change IsPullback a h' h b at hs
  change h' ≫ j' = i' ≫ f' at hs'
  letI : IsIntegral V := ChowCycleGroups.reducedClosureIntegral x.1
  letI : IsIntegral W := ChowCycleGroups.reducedClosureIntegral y.1
  letI : IsProper h := by
    letI : IsProper (h ≫ j) := hcomp.symm ▸ (inferInstance : IsProper (i ≫ f))
    exact IsProper.of_comp h j
  have hη : h (genericPoint V) = genericPoint W := by
    apply j.isEmbedding.injective
    have hix : i (genericPoint V) = x.1 := reducedClosure_genericPoint x.1
    have hjy : j (genericPoint W) = y.1 := reducedClosure_genericPoint y.1
    rw [← Scheme.Hom.comp_apply, hcomp, Scheme.Hom.comp_apply, hix, hjy]
  letI : IsDominant h := by
    constructor
    rw [DenseRange, dense_iff_closure_eq]
    apply Set.Subset.antisymm (Set.subset_univ _)
    rw [← genericPoint_closure (α := W)]
    apply closure_mono
    intro w hw
    have h : w = genericPoint W := hw
    exact ⟨genericPoint V, hη.trans h.symm⟩
  have hdim : topologicalKrullDim V = topologicalKrullDim W :=
    (ChowCycleGroups.reducedClosureDimension x.1).trans
      (hxd.symm.trans (ChowCycleGroups.reducedClosureDimension y.1).symm)
  have hd₀ : f.residueDegree x.1 = h.residueDegree (genericPoint V) := by
    have hdeg := congrArg (fun q : V ⟶ Y ↦ q.residueDegree (genericPoint V)) hcomp
    have hiη : i (genericPoint V) = x.1 := reducedClosure_genericPoint x.1
    rw [residueDegree_comp, residueDegree_comp, residueDegree_preimmersion j,
      residueDegree_preimmersion i, one_mul, mul_one, hiη] at hdeg
    exact hdeg.symm
  letI : IsLocallyNoetherian W' := LocallyOfFiniteType.isLocallyNoetherian j'
  let s := r + (e : ℤ)
  let Cy := toCycle (flatPull g r e he (Finsupp.single y 1))
  let Cx := toCycle (flatPull g' r e he' (Finsupp.single x 1))
  ext z
  have hy : HasDimension (pointDim (f x.1)) r := y.property
  have hsingle : Finsupp.single y (f.residueDegree x.1 : ℤ) =
      (f.residueDegree x.1 : ℤ) • Finsupp.single y 1 := by simp
  rw [properPush_single, one_smul, pushGenerator, dite_eq_left hy]
  change flatPull g r e he (Finsupp.single y (f.residueDegree x.1 : ℤ)) z = _
  rw [hsingle, map_zsmul]
  change ((f.residueDegree x.1 : ℤ) • flatPull g r e he (Finsupp.single y 1)) z = _
  rw [Finsupp.smul_apply, smul_eq_mul,
    ← toCycle_apply_of_dim (flatPull g r e he (Finsupp.single y 1)) z,
    ← toCycle_apply_of_dim (properPush f' s (flatPull g' r e he' (Finsupp.single x 1))) z,
    ChowCycleGroups.properPushMap]
  have hm := map_apply_eq_finsum f' Cx z.1
  change _ = AlgebraicCycle.map f' pointDim pointDim Cx z.1
  rw [hm]
  change (f.residueDegree x.1 : ℤ) * Cy z.1 =
    ∑ᶠ t : {t : X' // f' t = z.1},
      (AlgebraicCycle.mapCoeff f' pointDim pointDim t.1 : ℤ) * Cx t.1
  by_cases hz : z.1 ∈ Set.range j'
  · obtain ⟨w, hw⟩ := hz
    have hdw : pointDim w = (s.toNat : WithBot ℕ∞) := by
      have H : pointDim (j' w) = pointDim w := pointDim_closedImmersion j' w
      exact H.symm.trans (hw ▸ z.property.2)
    have hwgen : w ∈ genericPoints W' := generic_of_pure_pointDim (j' ≫ g ≫ p)
      (fun u hu ↦ (ChowCycleGroups.flatInverseImagePure p g e he r y u hu).2) hdw
    have hbw : b w = h (genericPoint V) := by
      apply j.isEmbedding.injective
      have hbcomp : b ≫ j = j' ≫ g :=
        (J.comap g).subschemeMap_subschemeι J g (J.le_map_comap g)
      rw [hη, show j (genericPoint W) = y.1 from reducedClosure_genericPoint y.1,
        ← Scheme.Hom.comp_apply, hbcomp, Scheme.Hom.comp_apply]
      exact FlatPullbackOnChow.inverseImageDominates g y.1 w hwgen
    obtain ⟨hweight, hgeneric⟩ := weightedStalkLengths_equalDimension (j ≫ p) hs hdim w hbw hwgen
    let F := {u : V' // h' u = w}
    let G := {t : X' // f' t = z.1}
    let emb : F → G := fun u ↦ ⟨i' u.1, by
      rw [← Scheme.Hom.comp_apply, ← hs', Scheme.Hom.comp_apply, u.2, hw]⟩
    have hinj : Function.Injective emb := by
      intro u v H
      apply Subtype.ext
      apply i'.isEmbedding.injective
      exact congrArg (fun t : G ↦ t.val) H
    let term : G → ℤ := fun t ↦ (AlgebraicCycle.mapCoeff f' pointDim pointDim t.1 : ℤ) * Cx t.1
    have hsupport : Function.support term ⊆ Set.range emb := by
      intro t ht
      have hCx : Cx t.1 ≠ 0 := fun H ↦ ht (by simp [term, H])
      obtain ⟨u, hu, hu'⟩ := toCycle_flatPull_nonzero g' e he' x t.1 hCx
      have hh : h' u = w := by
        apply j'.isEmbedding.injective
        rw [← Scheme.Hom.comp_apply, hs', Scheme.Hom.comp_apply, hu', t.2, hw]
      exact ⟨⟨u, hh⟩, Subtype.ext hu'⟩
    have hterms : ∑ᶠ t : G, term t = ∑ᶠ u : F, term (emb u) := by
      rw [← finsum_mem_range hinj, ← finsum_mem_univ term]
      apply finsum_mem_inter_support_eq
      rw [Set.univ_inter, Set.inter_eq_right.mpr hsupport]
    have hterm (u : F) : term (emb u) = (h'.residueDegree u.1 : ℤ) *
        ((Module.length (V'.presheaf.stalk u.1) (V'.presheaf.stalk u.1)).toNat : ℤ) := by
      have hu := hgeneric u.1 u.2
      have heq : f'.residueDegree (i' u.1) = h'.residueDegree u.1 := by
        have H := congrArg (fun q : V' ⟶ Y' ↦ q.residueDegree u.1) hs'
        rw [residueDegree_comp, residueDegree_comp, residueDegree_preimmersion j',
          residueDegree_preimmersion i', one_mul, mul_one] at H
        exact H.symm
      have hdim' : pointDim (i' u.1) = pointDim (f' (i' u.1)) := by
        have H : pointDim (i' u.1) = pointDim u.1 := pointDim_closedImmersion i' u.1
        exact H.trans ((ChowCycleGroups.flatInverseImagePure (f ≫ p) g' e he' r x u.1 hu).2.trans
          ((emb u).2 ▸ z.property.2.symm))
      change (AlgebraicCycle.mapCoeff f' pointDim pointDim (i' u.1) : ℤ) * Cx (i' u.1) = _
      unfold AlgebraicCycle.mapCoeff
      rw [ite_eq_left hdim', heq, toCycle_flatPull_length (f ≫ p) g' e he' x u.1 hu]
    have hCy : Cy z.1 =
        ((Module.length (W'.presheaf.stalk w) (W'.presheaf.stalk w)).toNat : ℤ) :=
      hw ▸ toCycle_flatPull_length p g e he y w hwgen
    rw [hCy, hd₀, hterms, finsum_congr hterm, hweight]
  · have hy0 : Cy z.1 = 0 := by
      by_contra H
      obtain ⟨w, _, hw⟩ := toCycle_flatPull_nonzero g e he y z.1 H
      exact hz ⟨w, hw⟩
    rw [hy0, mul_zero]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro t
    have ht0 : Cx t.1 = 0 := by
      by_contra H
      obtain ⟨u, _, hu⟩ := toCycle_flatPull_nonzero g' e he' x t.1 H
      apply hz
      refine ⟨h' u, ?_⟩
      rw [← Scheme.Hom.comp_apply, hs', Scheme.Hom.comp_apply, hu, t.2]
    simp [ht0]

/-- Proper pushforward commutes with pure-dimensional flat pullback on cycles. -/
theorem cycleBaseChange : cycleBaseChangeType.{u} := by
  intro k _ X Y X' Y' p _ _ f g _ _ _ _ g' f' sq e he
  letI : Flat g' := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  letI : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  letI := noetherianSource p
  letI := noetherianSource f
  letI := noetherianSource g
  letI := noetherianSource f'
  let he' := pureRelativeDimension_baseChange sq.flip e he
  refine ⟨he', fun r ↦ ?_⟩
  apply Finsupp.addHom_ext
  intro x n
  have hn : Finsupp.single x n = n • Finsupp.single x (1 : ℤ) := by simp
  rw [hn, map_zsmul, map_zsmul]
  congr 1
  simp only [AddMonoidHom.comp_apply]
  have hle : pointDim (f x.1) ≤ pointDim x.1 := pointDim_map_le p f x.1
  rcases hle.lt_or_eq with hd | heq
  · exact cycleBaseChange_dimensionDrop p f g g' f' sq e he he' r x hd
  · exact cycleBaseChange_sameDimension p f g g' f' sq e he he' r x heq

/-- A cycle-level base change theorem descends to the corresponding Chow quotients. -/
theorem chowBaseChange_of_cycles (h : cycleBaseChangeType.{u}) :
    chowBaseChangeType.{u} := by
  intro k _ X Y X' Y' p _ _ f g _ _ _ _ g' f' sq e he
  letI : Flat g' := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  letI : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  letI : LocallyOfFiniteType g' :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq.flip inferInstance
  letI : QuasiCompact g' :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  letI := noetherianSource p
  letI := noetherianSource f
  letI := noetherianSource g
  letI := noetherianSource f'
  obtain ⟨he', hc⟩ := h p f g g' f' sq e he
  refine ⟨he', fun r ↦ ?_⟩
  obtain ⟨P, hP, _⟩ := ProperPushforwardOnChow.chowPushExists p f r
  obtain ⟨P', hP', _⟩ := ProperPushforwardOnChow.chowPushExists (g ≫ p) f' (r + (e : ℤ))
  let hg := FlatPullbackOnChow.preservesRelations p g e he r
  let hg' := FlatPullbackOnChow.preservesRelations (f ≫ p) g' e he' r
  refine ⟨P, P', hg, hg', hP, hP', ?_⟩
  ext a
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X r) a
  have A := DFunLike.congr_fun hP c
  have B := DFunLike.congr_fun hP' (flatPull g' r e he' c)
  have C := DFunLike.congr_fun (hc r) c
  change P (QuotientAddGroup.mk' _ c) = QuotientAddGroup.mk' _ (properPush f r c) at A
  change P' (QuotientAddGroup.mk' _ (flatPull g' r e he' c)) =
    QuotientAddGroup.mk' _ (properPush f' (r + (e : ℤ)) (flatPull g' r e he' c)) at B
  change flatPull g r e he (properPush f r c) =
    properPush f' (r + (e : ℤ)) (flatPull g' r e he' c) at C
  change (quotientPull g r e he hg) (P (QuotientAddGroup.mk' _ c)) = _
  rw [A]
  change QuotientAddGroup.mk' _ (flatPull g r e he (properPush f r c)) =
    P' (QuotientAddGroup.mk' _ (flatPull g' r e he' c))
  rw [B, C]

/-- Proper pushforward commutes with pure-dimensional flat pullback on Chow groups. -/
theorem chowBaseChange : chowBaseChangeType.{u} := chowBaseChange_of_cycles cycleBaseChange

end

end SchemeFoundations.ProperFlatChowBaseChange
