import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatProjectionSourceCoefficient
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociativityOfProperIntersections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.RamificationInertia.Inertia
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped BigOperators TensorProduct

universe u

namespace SchemeFoundations.FlatProjectionSourceCoefficient

open ChowCycleSpecs DivisorOrderSpecs
open _root_.Specs.SchemeFoundations.FlatProjectionSourceCoefficient
open _root_.Specs.SchemeFoundations.ProperIntersectionTorCycle
open P103.Specs.Ch10.Complexes (cycles)
open P103.Specs.Ch10.Comparison (LeftResolution)
open P103.Specs.Ch12.TorBaseChange
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (torRightEquiv)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.Specs (Tor)
open CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.Specs (cutoffEuler)

open private branchesEquivFiber branch_residueDegree branchStalkIsomorphism residueDegree_comp
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private finiteBranches from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DivisorOrdersAndNorms
open private support_pullback supportDim_le_of_pointDim_le pointDim_preimage_le from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private range_reducedClosureι reducedClosure_moduleSupport reducedClosure_moduleSupport_dim
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociativityOfProperIntersections
open private pointDim_map_le residueDegree_preimmersion
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow

open private generic_of_dimension_bound from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
open private torCongr from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.EqualCharacteristicIntersection

noncomputable section

set_option linter.style.haveILetI false

/-- For a finite algebra over a local ring every maximal ideal lies over the
closed point, and every prime over the closed point is maximal. -/
private def maximalIdealsEquivBranches {A S : Type u}
    [CommRing A] [IsLocalRing A] [CommRing S] [Algebra A S] [Module.Finite A S] :
    {q : Ideal S // q.IsMaximal} ≃ Branches A S where
  toFun q :=
    ⟨q.val, q.property.isPrime,
      ⟨(IsLocalRing.eq_maximalIdeal (letI := q.property
        Ideal.isMaximal_under_of_isIntegral_of_isMaximal q.val)).symm⟩⟩
  invFun q := ⟨q.val, by
    letI : q.val.IsPrime := q.property.1
    letI : q.val.LiesOver (IsLocalRing.maximalIdeal A) := q.property.2
    apply Ideal.IsIntegral.isMaximal_of_isMaximal_under (R := A)
    rw [← Ideal.over_def q.val (IsLocalRing.maximalIdeal A)]
    infer_instance⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private def finiteModelFibreEquiv {V Y : Scheme.{u}} (f : V ⟶ Y) (y : Y)
    {S : Type u} [CommRing S] [Algebra (Y.presheaf.stalk y) S] [Module.Finite (Y.presheaf.stalk y) S]
    (i : Spec (CommRingCat.of S) ⟶ V)
    (h : IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) S)))
      f (Y.fromSpecStalk y)) :
    {q : Ideal S // q.IsMaximal} ≃ {x : V // f x = y} :=
  maximalIdealsEquivBranches.trans (branchesEquivFiber f y i h)

private theorem finiteModelFibre_stalk_and_degree {V Y : Scheme.{u}} (f : V ⟶ Y) (y : Y)
    {S : Type u} [CommRing S] [Algebra (Y.presheaf.stalk y) S] [Module.Finite (Y.presheaf.stalk y) S]
    (i : Spec (CommRingCat.of S) ⟶ V)
    (h : IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) S)))
      f (Y.fromSpecStalk y)) (m : {q : Ideal S // q.IsMaximal}) :
    let x := finiteModelFibreEquiv f y i h m
    letI := m.property
    (∃ e : V.presheaf.stalk x.val ≅ CommRingCat.of (Localization.AtPrime m.val),
      (Y.presheaf.stalkCongr (Inseparable.of_eq x.property.symm)).hom ≫ f.stalkMap x.val ≫ e.hom =
        CommRingCat.ofHom ((algebraMap S (Localization.AtPrime m.val)).comp
          (algebraMap (Y.presheaf.stalk y) S))) ∧
    f.residueDegree x.val = m.val.inertiaDeg (Y.presheaf.stalk y) := by
  let q := maximalIdealsEquivBranches (A := Y.presheaf.stalk y) m
  exact ⟨branchStalkIsomorphism f y i h q, branch_residueDegree f y i h q⟩

private def coefficientTorRestrictScalars {A B S : Type u} [CommRing A] [CommRing B] [CommRing S]
    [Algebra A B] [Algebra A S] [Algebra B S]
    (N : ModuleCat.{u} A) (P : LeftResolution A N)
    (C : ModuleCat.{u} S) [Module A C] [Module B C]
    [IsScalarTower A B C] [IsScalarTower A S C] [IsScalarTower B S C] (i : ℕ) :
    RestrictScalars B S (restrictedTor (S := S) P C i) ≃ₗ[B]
      restrictedTor (S := B) P C i :=
  { Equiv.refl _ with
    map_add' := fun _ _ => rfl
    map_smul' := by
      intro a z
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      let zB : cycles (coefficientComplex (S := B) P.complex C) i := z
      change (Submodule.Quotient.mk ((algebraMap B S a) • z) : restrictedTor (S := B) P C i) =
        Submodule.Quotient.mk (a • zB)
      have hs : (algebraMap B S a) • (show C ⊗[A] P.complex.X i from z.val) =
          a • (show C ⊗[A] P.complex.X i from z.val) :=
        IsScalarTower.algebraMap_smul S a _
      exact congrArg Submodule.Quotient.mk (Subtype.ext hs) }

set_option maxHeartbeats 600000 in
/-- Resolve the base module before tensoring with a module over a further
algebra. The resulting homology carries the further algebra action. -/
private def flatMixedTorModel {A B S : Type u}
    [CommRing A] [CommRing B] [CommRing S] [Algebra A B] [Algebra A S] [Algebra B S]
    [Module.Flat A B] (N : ModuleCat.{u} A)
    (C : ModuleCat.{u} S) [Module A C] [Module B C]
    [IsScalarTower A B C] [IsScalarTower A S C] [IsScalarTower B S C]
    (P : LeftResolution A N) (hP : P.IsProjective) (i : ℕ) :
    Tor (ModuleCat.of B C) (ModuleCat.of B (B ⊗[A] N)) i ≃ₗ[B]
      RestrictScalars B S (restrictedTor (S := S) P C i) := by
  let M := ModuleCat.of B C
  let N' := ModuleCat.of B (B ⊗[A] N)
  let Q : LeftResolution B N' := P103.Ch12.TorBaseChange.extendedResolution (S := B) P
  let hQ : Q.IsProjective := P103.Ch12.TorBaseChange.extendedResolution_projective (S := B) P hP
  let e₁ : Tor M N' i ≃ₗ[B] commutativeTor Q M i := torRightEquiv M N' Q hQ i
  let e₂ : commutativeTor Q M i ≃ₗ[B] restrictedTor (S := B) P C i :=
    P103.Ch12.TorBaseChange.firstTorEquiv (S := B) P C i
  exact e₁.trans (e₂.trans (coefficientTorRestrictScalars (B := B) N P C i).symm)

/-- Localizing the algebra of coefficients commutes with homology of the
base resolution tensored with those coefficients. -/
private def coefficientTorBaseChange {A S T : Type u}
    [CommRing A] [CommRing S] [CommRing T]
    [Algebra A S] [Algebra A T] [Algebra S T] [IsScalarTower A S T] [Module.Flat S T]
    (N : ModuleCat.{u} A) (P : LeftResolution A N) (i : ℕ) :
    T ⊗[S] restrictedTor (S := S) P S i ≃ₗ[T] restrictedTor (S := T) P T i := by
  let term (M : ModuleCat.{u} A) : T ⊗[S] (S ⊗[A] M) ≃ₗ[T] T ⊗[A] M :=
    (TensorProduct.AlgebraTensorModule.assoc A S T T S M).symm.trans
      (TensorProduct.AlgebraTensorModule.congr (TensorProduct.AlgebraTensorModule.rid S T T)
        (LinearEquiv.refl A M))
  let E : extendComplex T (coefficientComplex (S := S) P.complex S) ≅
      coefficientComplex (S := T) P.complex T :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n => (term (P.complex.X n)).toModuleIso) (by
        intro n m _
        let f := (P.complex.d n m).hom
        let g := TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) f
        let h := TensorProduct.AlgebraTensorModule.map (LinearMap.id : T →ₗ[T] T) f
        apply ModuleCat.hom_ext
        change (h.comp (term (P.complex.X n)).toLinearMap) =
          (term (P.complex.X m)).toLinearMap.comp (g.baseChange T)
        apply TensorProduct.AlgebraTensorModule.ext
        intro t c
        simp only [LinearMap.comp_apply]
        induction c using TensorProduct.inductionOn with
        | tmul s p => rfl
        | add c d hc hd => simp only [TensorProduct.tmul_add, map_add, hc, hd])
  exact (P103.Ch12.TorBaseChange.homologyExtensionEquiv
    (coefficientComplex (S := S) P.complex S) i).trans
    (P103.Ch12.TorBaseChange.homologyIso E i)

private theorem quotient_localization_length {S : Type*} [CommRing S]
    (p q : Ideal S) [p.IsMaximal] [q.IsMaximal] :
    Module.length (Localization.AtPrime q) (LocalizedModule q.primeCompl (S ⧸ p)) =
      if p = q then 1 else 0 := by
  classical
  by_cases h : p = q
  · subst p
    rw [ite_eq_left rfl]
    letI : Field (S ⧸ q) := Ideal.Quotient.field q
    let T := Localization.AtPrime q
    let M := LocalizedModule q.primeCompl (S ⧸ q)
    let ι : (S ⧸ q) →ₗ[S] M := LocalizedModule.mkLinearMap q.primeCompl (S ⧸ q)
    have hs (s : q.primeCompl) : Function.Bijective (fun z : S ⧸ q => (s : S) • z) :=
      by
        change Function.Bijective (fun z : S ⧸ q => Ideal.Quotient.mk q (s : S) * z)
        have hn : Ideal.Quotient.mk q (s : S) ≠ 0 :=
          fun he => s.property (Ideal.Quotient.eq_zero_iff_mem.1 he)
        simpa only [mul_comm (Ideal.Quotient.mk q (s : S))] using
          mulRight_bijective₀ (Ideal.Quotient.mk q (s : S)) hn
    have hi : Function.Bijective ι := by
      constructor
      · exact (IsLocalizedModule.injective_iff_isRegular q.primeCompl ι).2 fun s => (hs s).1
      · intro z
        induction z using LocalizedModule.induction_on with
        | _ m s =>
          obtain ⟨a, ha⟩ := (hs s).2 m
          refine ⟨a, ?_⟩
          change LocalizedModule.mk a 1 = LocalizedModule.mk m s
          rw [LocalizedModule.mk_eq]
          exact ⟨1, by simpa [ha]⟩
    letI : IsSimpleModule S (S ⧸ q) := isSimpleModule_iff_quot_maximal.mpr ⟨q, ‹q.IsMaximal›, ⟨LinearEquiv.refl _ _⟩⟩
    letI : IsSimpleModule S M := IsSimpleModule.congr (LinearEquiv.ofBijective ι hi).symm
    haveI : IsSimpleModule T M := by
      refine isSimpleModule_iff_toSpanSingleton_surjective.mpr
        ⟨IsSimpleModule.nontrivial S M, ?_⟩
      intro x hx z
      obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective S hx z
      exact ⟨algebraMap S T a, (IsScalarTower.algebraMap_smul T a x).trans ha⟩
    exact Module.length_eq_one T M
  · rw [ite_eq_right h]
    obtain ⟨a, ha, haq⟩ := IsConcreteLE.not_le_iff_exists.mp
      (fun hle : p ≤ q => h (‹p.IsMaximal›.eq_of_le (‹q.IsMaximal›.ne_top) hle))
    haveI : Subsingleton (LocalizedModule q.primeCompl (S ⧸ p)) :=
      LocalizedModule.subsingleton_iff.2 fun z => ⟨a, haq, by
        change Ideal.Quotient.mk p a * z = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul]⟩
    exact Module.length_eq_zero

private abbrev restrictedLength (A S M : Type*)
    [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M] : ℕ∞ :=
  @Module.length A (RestrictScalars A S M) _ _ (RestrictScalars.module A S M)

/-- Length of a finite-length module through a finite algebra is the sum
of its lengths at the maximal ideals with their residue-module weights. -/
private theorem length_eq_sum_localized_lengths {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] [Fintype {p : Ideal S // p.IsMaximal}]
    {M : Type*} [AddCommGroup M] [Module S M] (hM : IsFiniteLength S M) :
    restrictedLength A S M =
      ∑ q : {p : Ideal S // p.IsMaximal},
        letI := q.property
        restrictedLength A S (S ⧸ q.val) *
          Module.length (Localization.AtPrime q.val) (LocalizedModule q.val.primeCompl M) := by
  classical
  induction hM with
  | @of_subsingleton M _ _ _ =>
    letI := RestrictScalars.module A S M
    have hzero : restrictedLength A S M = 0 :=
      @Module.length_eq_zero A (RestrictScalars A S M) _ _ (RestrictScalars.module A S M)
        (show Subsingleton (RestrictScalars A S M) from ‹Subsingleton M›)
    simp [hzero]
  | @of_simple_quotient M _ _ U hsimple _ ih =>
    letI := RestrictScalars.module A S M
    letI := RestrictScalars.module A S U
    letI := RestrictScalars.module A S (M ⧸ U)
    let f : RestrictScalars A S U →ₗ[A] RestrictScalars A S M :=
      { U.subtype with map_smul' := fun a x => U.subtype.map_smul (algebraMap A S a) x }
    let g : RestrictScalars A S M →ₗ[A] RestrictScalars A S (M ⧸ U) :=
      { U.mkQ with map_smul' := fun a x => U.mkQ.map_smul (algebraMap A S a) x }
    have he : Function.Exact U.subtype U.mkQ := by
      rw [LinearMap.exact_iff, Submodule.range_subtype, Submodule.ker_mkQ]
    have hlen : restrictedLength A S M = restrictedLength A S U + restrictedLength A S (M ⧸ U) :=
      @Module.length_eq_add_of_exact A (RestrictScalars A S M) _ _ (RestrictScalars.module A S M)
        (RestrictScalars A S U) (RestrictScalars A S (M ⧸ U)) _ _
        (RestrictScalars.module A S U) (RestrictScalars.module A S (M ⧸ U)) f g (Submodule.subtype_injective U)
      (Submodule.mkQ_surjective U) he
    have hloc (q : {p : Ideal S // p.IsMaximal}) :
        letI := q.property
        Module.length (Localization.AtPrime q.val) (LocalizedModule q.val.primeCompl M) =
          Module.length (Localization.AtPrime q.val) (LocalizedModule q.val.primeCompl U) +
            Module.length (Localization.AtPrime q.val) (LocalizedModule q.val.primeCompl (M ⧸ U)) := by
      letI := q.property
      let T := q.val.primeCompl
      exact Module.length_eq_add_of_exact (LocalizedModule.map T U.subtype) (LocalizedModule.map T U.mkQ)
        (LocalizedModule.map_injective T U.subtype (Submodule.subtype_injective U))
        (LocalizedModule.map_surjective T U.mkQ (Submodule.mkQ_surjective U))
        (LocalizedModule.map_exact T U.subtype U.mkQ he)
    rw [hlen, ih]
    simp only [hloc, mul_add, Finset.sum_add_distrib]
    congr 1
    letI := IsSimpleModule.nontrivial S (M ⧸ U)
    obtain ⟨m, hm⟩ := exists_ne (0 : M ⧸ U)
    let u := LinearMap.toSpanSingleton S (M ⧸ U) m
    have hu : Function.Surjective u := IsSimpleModule.toSpanSingleton_surjective S hm
    let p : Ideal S := LinearMap.ker u
    letI : p.IsMaximal := ⟨LinearMap.isCoatom_ker_of_surjective hu⟩
    let e : (S ⧸ p) ≃ₗ[S] M ⧸ U := u.quotKerEquivOfSurjective hu
    letI := RestrictScalars.module A S (S ⧸ p)
    let eR : RestrictScalars A S (S ⧸ p) ≃ₗ[A] RestrictScalars A S (M ⧸ U) :=
      { e.toEquiv with map_add' := e.map_add
                       map_smul' := fun a x => e.map_smul (algebraMap A S a) x }
    let q₀ : {q : Ideal S // q.IsMaximal} := ⟨p, inferInstance⟩
    have hlen' : restrictedLength A S (S ⧸ p) = restrictedLength A S (M ⧸ U) :=
      @LinearEquiv.length_eq A (RestrictScalars A S (S ⧸ p)) _ _ (RestrictScalars.module A S (S ⧸ p))
        (RestrictScalars A S (M ⧸ U)) _ (RestrictScalars.module A S (M ⧸ U)) eR
    rw [← hlen']
    have hp (q : {p : Ideal S // p.IsMaximal}) :
        letI := q.property
        Module.length (Localization.AtPrime q.val) (LocalizedModule q.val.primeCompl (M ⧸ U)) =
          if p = q.val then 1 else 0 := by
      letI := q.property
      let T := q.val.primeCompl
      let E := IsLocalizedModule.mapEquiv T (LocalizedModule.mkLinearMap T (S ⧸ p))
        (LocalizedModule.mkLinearMap T (M ⧸ U)) (Localization T) e
      exact E.length_eq.symm.trans (quotient_localization_length p q.val)
    simp_rw [hp]
    symm
    rw [Finset.sum_eq_single q₀]
    · simp [q₀]
    · intro q _ hq
      have hn : p ≠ q.val := fun he => hq (Subtype.ext he.symm)
      simp [hn]
    · intro h
      exact False.elim (h (Finset.mem_univ q₀))

/-- The length of a Tor module over the base is computed from the localized
coefficient complexes, with the residue-module length at each branch. -/
private theorem torLength_eq_sum_coefficients {A S : Type u} [CommRing A] [CommRing S]
    [Algebra A S] [Fintype {p : Ideal S // p.IsMaximal}]
    (N : ModuleCat.{u} A) (P : LeftResolution A N) (hP : P.IsProjective) (i : ℕ)
    (hfin : IsFiniteLength S (restrictedTor (S := S) P S i)) :
    Module.length A (Tor (ModuleCat.of A S) N i) =
      ∑ q : {p : Ideal S // p.IsMaximal},
        letI := q.property
        let T := Localization.AtPrime q.val
        restrictedLength A S (S ⧸ q.val) *
          Module.length T (restrictedTor (S := T) P T i) := by
  let M := restrictedTor (S := S) P S i
  letI := RestrictScalars.module A S M
  let E : RestrictScalars A S M ≃ₗ[A] Tor (ModuleCat.of A S) N i :=
    (coefficientTorRestrictScalars (B := A) N P (ModuleCat.of S S) i).trans
      (torRightEquiv (ModuleCat.of A S) N P hP i).symm
  have hE : restrictedLength A S M = Module.length A (Tor (ModuleCat.of A S) N i) :=
    @LinearEquiv.length_eq A (RestrictScalars A S M) _ _ (RestrictScalars.module A S M)
      _ _ _ E
  rw [← hE, length_eq_sum_localized_lengths hfin]
  apply Finset.sum_congr rfl
  intro q _
  letI := q.property
  let T := Localization.AtPrime q.val
  let iso : LocalizedModule q.val.primeCompl M ≃ₗ[T]
      restrictedTor (S := T) P T i :=
    (P103.Specs.Ch12.DerivedLocalization.localizationEquiv q.val.primeCompl M).symm.trans
      (coefficientTorBaseChange N P i)
  rw [iso.length_eq]

/-- The residue-module weight for a maximal branch of a finite algebra over
a local ring is its residue degree. -/
private theorem restrictedLength_quotient_eq_inertiaDeg
    {A S : Type*} [CommRing A] [IsLocalRing A] [CommRing S] [Algebra A S] [Module.Finite A S]
    (q : Ideal S) [q.IsMaximal] :
    restrictedLength A S (S ⧸ q) = (q.inertiaDeg A : ℕ∞) := by
  let p := IsLocalRing.maximalIdeal A
  have hq : (q.under A).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal q
  letI : q.LiesOver p := ⟨(IsLocalRing.eq_maximalIdeal hq).symm⟩
  letI : Field (A ⧸ p) := Ideal.Quotient.field p
  letI : Field (S ⧸ q) := Ideal.Quotient.field q
  let E : RestrictScalars A S (S ⧸ q) ≃ₗ[A] (S ⧸ q) :=
    { RestrictScalars.addEquiv A S (S ⧸ q) with
      map_smul' := fun a x => (RestrictScalars.addEquiv_map_smul A S (S ⧸ q) a x).trans
        (IsScalarTower.algebraMap_smul S a _) }
  have hE : restrictedLength A S (S ⧸ q) = Module.length A (S ⧸ q) :=
    @LinearEquiv.length_eq A (RestrictScalars A S (S ⧸ q)) _ _ (RestrictScalars.module A S (S ⧸ q))
      _ _ _ E
  rw [hE, Ideal.inertiaDeg_eq_of_isMaximal p q,
    Module.length_eq_of_surjective (R := A ⧸ p) Ideal.Quotient.mk_surjective,
    Module.length_eq_finrank]



/-- With finitely many maximal ideals, the localized submodule lattices
jointly detect strict inclusion, in both directions. -/
private theorem finiteLength_of_maximalLocalizations {S M : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [Finite {m : Ideal S // m.IsMaximal}]
    (h : ∀ (m : Ideal S) [m.IsMaximal],
      IsFiniteLength (Localization.AtPrime m) (LocalizedModule m.primeCompl M)) :
    IsFiniteLength S M := by
  let L (m : Ideal S) [m.IsMaximal] := LocalizedModule m.primeCompl M
  let l (m : Ideal S) [m.IsMaximal] := LocalizedModule.mkLinearMap m.primeCompl M
  let D (m : {m : Ideal S // m.IsMaximal}) := by
    letI := m.property
    exact Submodule (Localization.AtPrime m.val) (L m.val)
  let E : Submodule S M ↪o (∀ m, D m) :=
    OrderEmbedding.ofMapLEIff (fun U m => by
      letI := m.property
      exact U.localized' (Localization.AtPrime m.val) m.val.primeCompl (l m.val)) (by
      intro U V
      constructor
      · intro hle
        apply Submodule.le_of_localization_maximal L l
        intro m hm
        exact Submodule.restrictScalars_mono S (hle ⟨m, hm⟩)
      · intro hle m
        letI := m.property
        exact (Submodule.localized'gi (Localization.AtPrime m.val)
          m.val.primeCompl (l m.val)).gc.monotone_l hle)
  haveI (m : {m : Ideal S // m.IsMaximal}) : WellFoundedLT (D m) := by
    letI := m.property
    exact (isFiniteLength_iff_isNoetherian_isArtinian.mp (h m.val)).2
  haveI (m : {m : Ideal S // m.IsMaximal}) : WellFoundedLT (D m)ᵒᵈ := by
    letI := m.property
    exact isNoetherian_iff.mp (isFiniteLength_iff_isNoetherian_isArtinian.mp (h m.val)).1
  let E' (U : Submodule S M) (m : {m : Ideal S // m.IsMaximal}) : (D m)ᵒᵈ :=
    OrderDual.toDual (E U m)
  have hlt : WellFounded (· < · : Submodule S M → Submodule S M → Prop) :=
    Subrelation.wf (fun hlt => E.strictMono hlt) (InvImage.wf E wellFounded_lt)
  have hgt : WellFounded (· > · : Submodule S M → Submodule S M → Prop) :=
    Subrelation.wf (fun {U V} hlt => show E' U < E' V from E.strictMono hlt)
      (InvImage.wf E' wellFounded_lt)
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨_root_.isNoetherian_iff.mpr hgt, hlt⟩

attribute [local instance] RestrictScalars.moduleOrig

set_option backward.isDefEq.respectTransparency false in
/-- The branch comparisons use the actual stalk maps. The isomorphism on
the stalk of the closed subscheme determines the action of the ambient stalk. -/
private theorem stalkTor_length_eq_branch {X Y V : Scheme.{u}}
    (j : V ⟶ X) [IsClosedImmersion j] (f : X ⟶ Y) [Flat f]
    (H : Y.Modules) [H.IsQuasicoherent] (v : V) (z : Y) (hv : (j ≫ f) v = z)
    {S : Type u} [CommRing S] [Algebra (Y.presheaf.stalk z) S]
    (m : Ideal S) [m.IsMaximal]
    (iso : V.presheaf.stalk v ≅ CommRingCat.of (Localization.AtPrime m))
    (hiso : (Y.presheaf.stalkCongr (Inseparable.of_eq hv.symm)).hom ≫
      (j ≫ f).stalkMap v ≫ iso.hom =
        CommRingCat.ofHom ((algebraMap S (Localization.AtPrime m)).comp
          (algebraMap (Y.presheaf.stalk z) S)))
    (P : LeftResolution (Y.presheaf.stalk z) (stalkModule H z)) (hP : P.IsProjective)
    (n : ℕ) :
    let T := Localization.AtPrime m
    Module.length (X.presheaf.stalk (j v))
      (stalkTor (closedModule j) ((Scheme.Modules.pullback f).obj H) (j v) n) =
      Module.length T (restrictedTor (S := T) P T n) := by
  subst z
  let A := Y.presheaf.stalk ((j ≫ f) v)
  letI : Algebra A S := ‹Algebra (Y.presheaf.stalk ((j ≫ f) v)) S›
  let B := X.presheaf.stalk (j v)
  let T := Localization.AtPrime m
  let N := stalkModule H ((j ≫ f) v)
  letI : Algebra A B := (f.stalkMap (j v)).hom.toAlgebra
  letI : Algebra A T := inferInstanceAs (Algebra A (Localization m.primeCompl))
  letI : Algebra B T := (iso.hom.hom.comp (j.stalkMap v).hom).toAlgebra
  letI : Module.Flat A B := Flat.stalkMap f (j v)
  have hmaps : algebraMap A T = (algebraMap B T).comp (algebraMap A B) := by
    simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
      Category.id_comp, Scheme.Hom.stalkMap_comp] at hiso
    exact (congrArg CommRingCat.Hom.hom hiso).symm
  letI : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq' hmaps
  letI : Module B (V.presheaf.stalk v) := Module.compHom _ (j.stalkMap v).hom
  obtain ⟨ej⟩ := ProperIntersectionTorCycle.closedModuleStalkEquiv j v
  obtain ⟨ef⟩ := CartierRestrictionStalks.pullbackStalkTensor f H (j v)
  let isoRing := RingEquiv.ofBijective iso.hom.hom (ConcreteCategory.bijective_of_isIso iso.hom)
  let e : (V.presheaf.stalk v) ≃ₗ[B] T :=
    { isoRing.toAddEquiv with
      map_smul' := fun b a => isoRing.map_mul ((j.stalkMap v) b) a }
  let E := torCongr
    (M := stalkModule (closedModule j) (j v)) (M' := ModuleCat.of B T)
    (N := stalkModule ((Scheme.Modules.pullback f).obj H) (j v))
    (N' := ModuleCat.of B (B ⊗[A] N)) (ej.trans e) ef n
  let M := restrictedTor (S := T) P T n

  have hsurj : Function.Surjective (algebraMap B T) :=
    isoRing.surjective.comp (j.stalkMap_surjective v)
  letI : Module B (RestrictScalars B T M) := RestrictScalars.module B T M
  let eTor : Tor (ModuleCat.of B T) (ModuleCat.of B (B ⊗[A] N)) n ≃ₗ[B]
      RestrictScalars B T M := flatMixedTorModel (B := B) N (ModuleCat.of T T) P hP n
  have hlen : Module.length B (RestrictScalars B T M) = Module.length T M := by
    exact Module.length_eq_of_surjective (R := T) (M := RestrictScalars B T M) hsurj
  exact E.length_eq.trans (eTor.length_eq.trans hlen)

/-- Compute one coefficient of proper pushforward by summing over a finite
list of distinct points exhausting the relevant fibre of the support. -/
private theorem properPush_apply_eq_sum {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    {d : ℤ} (c : Cycles X d) (z : CyclePoint Y d) {ι : Type*} [Fintype ι]
    (w : ι ↪ CyclePoint X d) (hw : ∀ i, f (w i).val = z.val)
    (hex : ∀ v ∈ c.support, f v.val = z.val → v ∈ Set.range w) :
    properPush f d c z = ∑ i, (f.residueDegree (w i).val : ℤ) * c (w i) := by
  classical
  unfold properPush
  rw [Finsupp.liftAddHom_apply, Finsupp.sum_apply]
  change (∑ v ∈ c.support, (c v • pushGenerator f v) z) = _
  have term (v : CyclePoint X d) :
      (c v • pushGenerator f v) z =
        if f v.val = z.val then (f.residueDegree v.val : ℤ) * c v else 0 := by
    by_cases hv : f v.val = z.val
    · have hh : HasDimension (pointDim (f v.val)) d := hv ▸ z.property
      have hvz : (⟨f v.val, hh⟩ : CyclePoint Y d) = z := Subtype.ext hv
      rw [pushGenerator, dite_eq_left hh, hvz, Finsupp.smul_apply, Finsupp.single_eq_same, ite_eq_left hv]
      exact mul_comm _ _
    · by_cases hh : HasDimension (pointDim (f v.val)) d
      · have hne : (⟨f v.val, hh⟩ : CyclePoint Y d) ≠ z := fun h => hv (congrArg Subtype.val h)
        rw [pushGenerator, dite_eq_left hh, Finsupp.smul_apply, Finsupp.single_eq_of_ne' hne, smul_zero, ite_eq_right hv]
      · simp [pushGenerator, hh, hv]
  simp only [term, ← Finset.sum_filter]
  rw [← Finset.sum_map Finset.univ w (fun v => (f.residueDegree v.val : ℤ) * c v)]
  refine Finset.sum_subset (fun v hv => ?_) (fun v hv hnv => ?_)
  · obtain ⟨i, rfl⟩ := hex v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
    have hn : w i ∉ c.support := fun h => hnv (Finset.mem_filter.mpr ⟨h, hw i⟩)
    rw [Finsupp.notMem_support_iff.mp hn, mul_zero]

private theorem embeddingDim_le {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] (n : ℕ)
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) (v : X) :
    (IsLocalRing.maximalIdeal (X.presheaf.stalk v)).spanFinrank ≤ n := by
  obtain ⟨N, h, r, hN, hh, _, hsum⟩ := IntegralSchemeDimension.stalk_dimension k X p v
  have hNn : N = n := by exact_mod_cast hN.symm.trans hn
  let R := X.presheaf.stalk v
  haveI : IsRegularLocalRing R := ProperIntersectionTorCycle.smoothStalks p v
  have hdim : ringKrullDim R =
      ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) :=
    CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.ringKrullDim_eq_regularLocalDimension R
  have eH : (IsLocalRing.maximalIdeal R).spanFinrank = h := by
    exact_mod_cast hdim.symm.trans hh
  change (IsLocalRing.maximalIdeal R).spanFinrank ≤ n
  omega

private theorem cast_cycles_apply {X : Scheme.{u}} {a b : ℤ} (h : a = b)
    (c : Cycles X a) (v : CyclePoint X b) :
    (cast (congrArg (Cycles X) h) c : Cycles X b) v =
      c (cast (congrArg (CyclePoint X) h.symm) v) := by
  subst b
  rfl

private theorem cast_cyclePoint_val {X : Scheme.{u}} {a b : ℤ} (h : a = b)
    (v : CyclePoint X a) :
    (cast (congrArg (CyclePoint X) h) v : CyclePoint X b).val = v.val := by
  subst b
  rfl

set_option maxHeartbeats 1800000 in
theorem pushed_intersection_coefficient : pushedIntersectionCoefficientType.{u} := by
  classical
  intro k _ _ X Y _ _ _ _ p q _ _ _ _ _ _ f _ _ hf nx ny hnx hny e he hd r s x y
  dsimp only
  intro hproper z hz S a ha i hi
  let d := r + s - (ny : ℤ)
  let d' := r + (s + (e : ℤ)) - (nx : ℤ)
  have hgrade : d' = d := by dsimp [d', d]; omega
  let j := reducedClosureι x.val
  let g := j ≫ f
  let A := Y.presheaf.stalk z.val
  letI : Algebra A S := a.hom.toAlgebra
  letI : Module.Finite A S := ha
  haveI : LocallyOfFiniteType f := by
    have : LocallyOfFiniteType (f ≫ q) := hf.symm ▸ (inferInstance : LocallyOfFiniteType p)
    exact locallyOfFiniteType_of_comp f q
  let H := closedModule (reducedClosureι y.val)
  let F := closedModule j
  let G := (Scheme.Modules.pullback f).obj H
  have hH : IsCoherent H := ChowCycleGroups.closedModuleCoherent (reducedClosureι y.val)
  have hF : IsCoherent F := ChowCycleGroups.closedModuleCoherent j
  have hG : IsCoherent G := CartierRestrictionStalks.coherentPullback f H hH
  letI : H.IsQuasicoherent := coherent_isQuasicoherent hH
  have hsF : moduleSupport F = closure ({x.val} : Set X) := reducedClosure_moduleSupport x.val
  have hsH : moduleSupport H = closure ({y.val} : Set Y) := reducedClosure_moduleSupport y.val
  have hsG : moduleSupport G = f ⁻¹' closure ({y.val} : Set Y) :=
    (support_pullback f H hH).trans (congrArg (f ⁻¹' ·) hsH)
  have hFd : topologicalKrullDim (moduleSupport F) ≤ dimBound r :=
    reducedClosure_moduleSupport_dim x
  have hHd : topologicalKrullDim (moduleSupport H) ≤ dimBound s :=
    reducedClosure_moduleSupport_dim y
  have hGd : topologicalKrullDim (moduleSupport G) ≤ dimBound (s + (e : ℤ)) := by
    have hs := y.property.1
    have hse : 0 ≤ s + (e : ℤ) := by omega
    have hnat : (s + (e : ℤ)).toNat = s.toNat + e := by omega
    rw [dimBound, ite_eq_left hse, hnat, hsG]
    refine supportDim_le_of_pointDim_le (isClosed_closure.preimage f.continuous) _ ?_
    intro w hw
    exact pointDim_preimage_le q f e he isClosed_closure s.toNat (by
      rw [← hsH]
      simpa only [dimBound, ite_eq_left hs] using hHd) w hw
  have hFGclosed : IsClosed (moduleSupport F ∩ moduleSupport G) :=
    (ChowCycleGroups.moduleSupportClosed F hF).inter (ChowCycleGroups.moduleSupportClosed G hG)
  have hFGd : topologicalKrullDim ↥(moduleSupport F ∩ moduleSupport G) ≤ dimBound d := by
    apply supportDim_le_of_pointDim_le hFGclosed
    intro w hw
    rw [hsF, hsG] at hw
    exact hproper w hw.1 hw.2
  have hFcycle : moduleCycle r F = Finsupp.single x 1 :=
    AssociativityOfProperIntersections.moduleCycle_reducedClosure x
  have hGcycle : moduleCycle (s + (e : ℤ)) G =
      flatPull f s e he (Finsupp.single y 1) := by
    rw [← AssociativityOfProperIntersections.moduleCycle_reducedClosure y]
    exact CartierFlatModuleCycles.flatModuleCycle q f e he H s hH hHd
  choose T hT hT_support using fun n => ProperIntersectionTorCycle.coherentTor F G n hF hG
  obtain ⟨_, hprod⟩ := ProperIntersectionTorCycle.coherentProduct p nx hnx F G r (s + (e : ℤ))
    hF hG hFd hGd (show topologicalKrullDim ↥(moduleSupport F ∩ moduleSupport G) ≤ dimBound d' by
      rw [hgrade]
      exact hFGd) T hT
  let c : Cycles X d := cast (congrArg (Cycles X) hgrade)
    (cycleProduct nx (Finsupp.single x 1) (flatPull f s e he (Finsupp.single y 1)))
  change properPush f d c z = _
  have hungraded : cycleProduct nx (Finsupp.single x 1) (flatPull f s e he (Finsupp.single y 1)) =
      ∑ n ∈ Finset.range (nx + 1), ((-1 : ℤ) ^ n) • moduleCycle d' (T n) := by
    rwa [hFcycle, hGcycle] at hprod
  have hlocal (w : CyclePoint X d) :
      c w = torCoefficient F G w.val := by
    rw [show c = cast (congrArg (Cycles X) hgrade)
      (cycleProduct nx (Finsupp.single x 1) (flatPull f s e he (Finsupp.single y 1))) from rfl,
      hungraded, cast_cycles_apply hgrade]
    let w' := cast (congrArg (CyclePoint X) hgrade.symm) w
    have hw' : w'.val = w.val := cast_cyclePoint_val hgrade.symm w
    exact (ProperIntersectionTorCycle.torSheafCycleSum_apply p nx hnx d' F G hF
      (hgrade.symm ▸ hFGd) T hT w').trans (congrArg (torCoefficient F G) hw')
  have hsupport (w : CyclePoint X d) (hw : w ∈ c.support) : w.val ∈ closure ({x.val} : Set X) := by
    rw [← hsF]
    by_contra hwF
    apply Finsupp.mem_support_iff.mp hw
    rw [show c = cast (congrArg (Cycles X) hgrade)
      (cycleProduct nx (Finsupp.single x 1) (flatPull f s e he (Finsupp.single y 1))) from rfl,
      hungraded, cast_cycles_apply hgrade, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro n _
    let w' := cast (congrArg (CyclePoint X) hgrade.symm) w
    have hw' : w'.val = w.val := cast_cyclePoint_val hgrade.symm w
    have hsub := hT_support n
    have hdim := (IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le.trans hFGd
    change ((-1 : ℤ) ^ n) • moduleCycle d' (T n) w' = 0
    rw [ProperIntersectionTorCycle.moduleCycle_eq_length p d' (T n) (hT n).1
      (hgrade.symm ▸ hdim) w']
    haveI : Subsingleton (ModuleStalk (T n) w'.val) :=
      not_nontrivial_iff_subsingleton.mp (fun ht => hwF (hw' ▸ (hsub ht).1))
    rw [Module.length_eq_zero]
    simp
  let B := {m : Ideal S // m.IsMaximal}
  letI : Finite (Branches A S) := finiteBranches
  letI : Finite B := Finite.of_equiv _ (maximalIdealsEquivBranches (A := A) (S := S)).symm
  letI : Fintype B := Fintype.ofFinite B
  let b : B ≃ {v : reducedClosure x.val // g v = z.val} := finiteModelFibreEquiv g z.val i hi
  have hpoint (m : B) : HasDimension (pointDim (j (b m).val)) d := by
    have hu : j (b m).val ∈ closure ({x.val} : Set X) :=
      (range_reducedClosureι x.val) ▸ Set.mem_range_self _
    have hv : f (j (b m).val) = z.val := (b m).property
    have hle := hproper _ hu (hv.symm ▸ hz.2)
    have hge := pointDim_map_le q f (j (b m).val)
    rw [hv, z.property.2] at hge
    rw [dimBound, ite_eq_left z.property.1] at hle
    exact ⟨z.property.1, le_antisymm hle hge⟩
  let w : B ↪ CyclePoint X d := ⟨fun m => ⟨j (b m).val, hpoint m⟩, by
    intro m m' heq
    have hval : j (b m).val = j (b m').val := congrArg (fun v : CyclePoint X d => v.val) heq
    exact b.injective (Subtype.ext (j.isClosedEmbedding.injective hval))⟩
  have hw (m : B) : f (w m).val = z.val := (b m).property
  have hwS (m : B) : (w m).val ∈ moduleSupport F ∩ moduleSupport G := by
    rw [hsF, hsG]
    refine ⟨(range_reducedClosureι x.val) ▸ Set.mem_range_self _, ?_⟩
    change f (w m).val ∈ closure ({y.val} : Set Y)
    rw [hw m]
    exact hz.2
  have hex (v : CyclePoint X d) (hv : v ∈ c.support) (hfz : f v.val = z.val) :
      v ∈ Set.range w := by
    have hv' : v.val ∈ Set.range j := (range_reducedClosureι x.val).symm ▸ hsupport v hv
    obtain ⟨v', hv'⟩ := hv'
    let vf : {v : reducedClosure x.val // g v = z.val} :=
      ⟨v', (congrArg f hv').trans hfz⟩
    refine ⟨b.symm vf, Subtype.ext ?_⟩
    change j (b (b.symm vf)).val = v.val
    rw [b.apply_symm_apply]
    exact hv'
  let N := stalkModule H z.val
  let P := P103.Ch11.ExtTorDefinitions.resolutionFamily A N
  have hbranch (m : B) (n : ℕ) :
      letI := m.property
      let L := Localization.AtPrime m.val
      Module.length (X.presheaf.stalk (w m).val) (stalkTor F G (w m).val n) =
        Module.length L (restrictedTor (S := L) P.val L n) := by
    letI := m.property
    obtain ⟨⟨iso, hiso⟩, _⟩ := finiteModelFibre_stalk_and_degree g z.val i hi m
    exact stalkTor_length_eq_branch j f H (b m).val z.val (b m).property m.val iso hiso
      P.val P.property n
  have hdeg (m : B) : letI := m.property; f.residueDegree (w m).val = m.val.inertiaDeg A := by
    letI := m.property
    have h := (finiteModelFibre_stalk_and_degree g z.val i hi m).2
    rw [residueDegree_comp, residueDegree_preimmersion j, mul_one] at h
    exact h
  have hlength (m : B) (n : ℕ) :
      IsFiniteLength (X.presheaf.stalk (w m).val) (stalkTor F G (w m).val n) :=
    ProperIntersectionTorCycle.stalkTorFiniteLength F G (w m).val hF hG
      (generic_of_dimension_bound p d _ hFGclosed hFGd (w m) (hwS m)) n
  have hsum (n : ℕ) :
      ((Module.length A (Tor (ModuleCat.of A S) N n)).toNat : ℤ) =
        ∑ m : B, (f.residueDegree (w m).val : ℤ) *
          ((Module.length (X.presheaf.stalk (w m).val) (stalkTor F G (w m).val n)).toNat : ℤ) := by
    let M := restrictedTor (S := S) P.val S n
    have hM : IsFiniteLength S M := by
      apply finiteLength_of_maximalLocalizations
      intro J hJ
      let L := Localization.AtPrime J
      let E : LocalizedModule J.primeCompl M ≃ₗ[L] restrictedTor (S := L) P.val L n :=
        (P103.Specs.Ch12.DerivedLocalization.localizationEquiv J.primeCompl M).symm.trans
          (coefficientTorBaseChange N P.val n)
      rw [← Module.length_ne_top_iff, E.length_eq, ← hbranch ⟨J, hJ⟩ n]
      exact Module.length_ne_top_iff.mpr (hlength ⟨J, hJ⟩ n)
    have hsum' : Module.length A (Tor (ModuleCat.of A S) N n) =
        ∑ m : B, (f.residueDegree (w m).val : ℕ∞) *
          Module.length (X.presheaf.stalk (w m).val) (stalkTor F G (w m).val n) := by
      rw [torLength_eq_sum_coefficients N P.val P.property n hM]
      apply Finset.sum_congr rfl
      intro m _
      letI := m.property
      rw [restrictedLength_quotient_eq_inertiaDeg]
      exact congrArg₂ (fun (deg : ℕ) (len : ℕ∞) => (deg : ℕ∞) * len) (hdeg m).symm (hbranch m n).symm
    rw [hsum', ENat.toNat_sum, Nat.cast_sum]
    · simp only [ENat.toNat_mul, ENat.toNat_natCast, Nat.cast_mul]
    · intro m _
      exact WithTop.mul_ne_top (ENat.natCast_ne_top _) (Module.length_ne_top_iff.mpr (hlength m n))
  letI : IsRegularLocalRing A := ProperIntersectionTorCycle.smoothStalks q z.val
  letI : Module.Finite A (ModuleCat.of A S) := inferInstanceAs (Module.Finite A S)
  have hqcut := CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.cutoffEuler_eq_of_vanishes_above
    (ModuleCat.of A S) N (IsLocalRing.maximalIdeal A).spanFinrank nx
    ((embeddingDim_le q ny hny z.val).trans (by omega))
    (fun n hn =>
      CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.tor_vanishes_above
        (ModuleCat.of A S) N _ (CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.ringKrullDim_eq_regularLocalDimension A) n hn)
  have hwcut (m : B) :
      torCoefficient F G (w m).val =
        cutoffEuler (stalkModule F (w m).val) (stalkModule G (w m).val) nx := by
    exact (CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler.cutoffEuler_eq_of_vanishes_above
      (stalkModule F (w m).val) (stalkModule G (w m).val) _ nx
      (embeddingDim_le p nx hnx (w m).val)
      (fun n hn => ProperIntersectionTorCycle.stalkTorVanishes p F G (w m).val hF n hn)).symm
  rw [properPush_apply_eq_sum f c z w hw hex]
  simp_rw [hlocal, hwcut]
  change _ = cutoffEuler (ModuleCat.of A S) N (IsLocalRing.maximalIdeal A).spanFinrank
  change cutoffEuler (ModuleCat.of A S) N nx =
    cutoffEuler (ModuleCat.of A S) N (IsLocalRing.maximalIdeal A).spanFinrank at hqcut
  rw [← hqcut]
  unfold cutoffEuler
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

end

end SchemeFoundations.FlatProjectionSourceCoefficient
