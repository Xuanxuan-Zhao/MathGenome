import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaNormalCover
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaDvrCover
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Factorial
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegDepth
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.RegularAuxiliaryRings
import Mathlib.RingTheory.KrullDimension.Polynomial

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open scoped AlgebraicGeometry TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.EtaDvrCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

lemma etaleBound {A B : Type u} [CommRing A] [CommRing B]
    [IsRegularRing A] (f : A →+* B) (hf : f.Etale) :
    IsRegularRing B ∧ ringKrullDim B ≤ ringKrullDim A := by
  let := f.toAlgebra
  have : Algebra.Etale A B := RingHom.etale_algebraMap.mp hf
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  suffices h : ∀ (q : Ideal B) [q.IsPrime],
      IsRegularLocalRing (Localization.AtPrime q) ∧
      ringKrullDim (Localization.AtPrime q) ≤ ringKrullDim A by
    refine ⟨(CommutativeAlgebraNotes.Excellence.regularRing_iff B).mp (fun q _ => (h q).1),
      (ringKrullDim_le_iff_isMaximal_height_le _).mpr ?_⟩
    intro q hq
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q)]
    exact (h q).2
  intro q hq
  let p := q.under A
  let Ap := Localization.AtPrime p
  let Bq := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap Ap Bq) := by
    rw [Localization.AtPrime.algebraMap_eq p q]
    infer_instance
  have : Algebra.EssFiniteType Ap Bq := .of_comp A _ _
  have hfield : IsField (Bq ⧸ (maximalIdeal Ap).map (algebraMap Ap Bq)) :=
    Algebra.FormallyUnramified.isField_quotient_map_maximalIdeal
  let := hfield.toField
  refine ⟨CommutativeAlgebraNotes.isRegularLocalRing_of_flatLocal_of_regularClosedFiber
    Ap Bq (by infer_instance) (by infer_instance), ?_⟩
  rw [(AdvCommAlg.CohenMacaulay.SerreFlatTransfer.flatLocal_ring_formulas Ap Bq).1,
    ringKrullDim_eq_zero_of_isField hfield, add_zero,
    IsLocalization.AtPrime.ringKrullDim_eq_height p Ap]
  exact p.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top inferInstance)

theorem regular : Specs.GeoVolumeTwo.EtaDvrCover.regular.{u} := by
  intro A _ _ _ X f _ x
  obtain ⟨U,hU,V,hV,hx,_,hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) x
  let R := Γ(Spec (.of A), ⊤)
  let e : R ≃+* A := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  have hd := IsDiscreteValuationRing.ringKrullDim_eq_one A
  have : IsRegularLocalRing A := (RegDepth.dimensionOne A hd).2.mpr inferInstance
  have : IsRegularRing A := (CommutativeAlgebraNotes.Excellence.regularRing_iff A).mp
    (fun p _ => AdvCommAlg.CohenMacaulay.regularLocal_localization_atPrime A p)
  have : IsRegularRing R := IsRegularRing.of_ringEquiv e.symm
  obtain ⟨hu,du⟩ := etaleBound _ (Scheme.Hom.etale_appLE (𝟙 (Spec (.of A)))
    (isAffineOpen_top _) hU (by simp))
  obtain ⟨g,_,hg⟩ := hs.exists_etale_mvPolynomial
  have : IsRegularRing (MvPolynomial (Fin 1) Γ(Spec (.of A), U)) :=
    MvPolynomial.isRegularRing_of_isRegularRing _
  obtain ⟨hv,dv⟩ := etaleBound g hg
  let q := hV.primeIdealOf ⟨x,hx⟩
  let := X.presheaf.algebra_section_stalk (⟨x,hx⟩ : V)
  have : IsLocalization.AtPrime (X.presheaf.stalk x) q.asIdeal :=
    hV.isLocalization_stalk ⟨x,hx⟩
  let a := IsLocalization.algEquiv q.asIdeal.primeCompl (X.presheaf.stalk x)
    (Localization.AtPrime q.asIdeal)
  refine ⟨IsRegularLocalRing.of_ringEquiv a.symm.toRingEquiv, ?_⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal (X.presheaf.stalk x)]
  refine (q.asIdeal.height_le_ringKrullDim_of_ne_top q.isPrime.ne_top).trans (dv.trans ?_)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, Nat.card_fin, Nat.cast_one]
  exact (add_le_add_left du 1).trans_eq (by rw [ringKrullDim_eq_of_ringEquiv e, hd, one_add_one_eq_two])

section Orders
variable {A K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]

/-- Evaluation at the generic section can have negative valuation. -/
lemma order_dvd_of_power (π : A) (hπ : maximalIdeal A = Ideal.span {π})
    (v : Aˣ) (a : ℤ) (m : ℕ) (w : K)
    (hw : w ^ m = algebraMap A K v.val * algebraMap A K π ^ a) :
    (m : ℤ) ∣ a := by
  have hp : π ≠ 0 := by
    intro he
    apply IsDiscreteValuationRing.not_a_field' (R := A)
    rw [hπ, he, Ideal.span_singleton_eq_bot.mpr rfl]
  have hp' : algebraMap A K π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hp
  have hne : w ^ m ≠ 0 := hw.symm ▸
    mul_ne_zero (v.isUnit.map (algebraMap A K)).ne_zero (zpow_ne_zero _ hp')
  have hd := IsDiscreteValuationRing.ringKrullDim_eq_one A
  by_cases hm : m = 0
  · have h := RegDepth.uniqueOrder A hd K π hπ _ hne
    refine ⟨0, h.unique ⟨v,hw⟩ ⟨1,?_⟩⟩
    simp [hm]
  have hn : w ≠ 0 := fun he => hne (by rw [he, zero_pow hm])
  obtain ⟨b,⟨u,hu⟩,_⟩ := RegDepth.uniqueOrder A hd K π hπ w hn
  refine ⟨b, (RegDepth.uniqueOrder A hd K π hπ _ hne).unique ⟨v,hw⟩ ⟨u ^ m,?_⟩⟩
  rw [hu, mul_pow, Units.val_pow_eq_pow_val, map_pow, mul_comm (m : ℤ), zpow_mul, zpow_natCast]

lemma schemeOrder_dvd {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (x : X) (hx : Order.coheight x = 1) (m : ℕ)
    (v : (X.presheaf.stalk x)ˣ) (b : X.functionField) :
    (m : ℤ) ∣ Scheme.ord (algebraMap (X.presheaf.stalk x) X.functionField v.val * b ^ m) x := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have hu : X.ordHom x hx (algebraMap (X.presheaf.stalk x) X.functionField v.val) = 1 :=
    Ring.ordFrac_of_isUnit v.isUnit
  by_cases hb : b ^ m = 0
  · simp [hb]
  refine ⟨Scheme.ord b x, (Scheme.ord_eq_iff hx
    (mul_ne_zero (v.isUnit.map _).ne_zero hb)).mpr ?_⟩
  rw [map_mul, hu, one_mul, map_pow, ← nsmul_eq_mul, ofAdd_nsmul, WithZero.coe_pow]
  by_cases h : b = 0
  · have : m = 0 := by by_contra hn; exact hb (by rw [h, zero_pow hn])
    simp [this]
  rw [(Scheme.ord_eq_iff hx h).mp rfl]
end Orders

open AdvCommAlg.Normality
abbrev DivPrime (R : Type u) [CommRing R] :=
  {p : PrimeSpectrum R // p.asIdeal.height = 1}

section Factor
variable {R K : Type u} [CommRing R] [IsDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

lemma prod_power {ι : Type u} (g : ι → K) (d : ι →₀ ℤ) (m : ℕ)
    (hd : ∀ p, (m : ℤ) ∣ d p) :
    ∃ b : K, d.prod (fun p n => g p ^ n) = b ^ m := by
  choose e he using hd
  refine ⟨∏ p ∈ d.support, g p ^ e p, ?_⟩
  rw [Finsupp.prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun p _ => by
    rw [he p, mul_comm (m : ℤ), zpow_mul, zpow_natCast]

/-- All primes other than the chosen special prime have order divisible by m. -/
lemma factor_vertical [IsRegularLocalRing R] (hd : ringKrullDim R ≤ 2)
    (π : R) (s : DivPrime R) (hs : s.val.asIdeal = Ideal.span {π})
    (z : K) (hz : z ≠ 0) (m : ℕ)
    (hh : ∀ p : DivPrime R, p ≠ s → ∀ g : R, p.val.asIdeal = Ideal.span {g} →
      ∀ n : ℤ, (∃ b : (Localization.AtPrime p.val.asIdeal)ˣ,
        z = atPrimeToFractionField R K p.val b * algebraMap R K g ^ n) → (m : ℤ) ∣ n) :
    ∃ (a : ℤ) (v : Rˣ) (b : K),
      z = algebraMap R K v.val * algebraMap R K π ^ a * b ^ m ∧
      ∃ c : (Localization.AtPrime s.val.asIdeal)ˣ,
        z = atPrimeToFractionField R K s.val c * algebraMap R K π ^ a := by
  classical
  have generators (p : DivPrime R) : ∃ g : R, p.val.asIdeal = Ideal.span {g} := by
    have := Factorial.principal R hd p.val.asIdeal p.property
    exact Submodule.IsPrincipal.principal _
  choose f hf using generators
  let g := Function.update f s π
  have hg (p : DivPrime R) : p.val.asIdeal = Ideal.span {g p} := by
    by_cases he : p = s
    · subst p; simpa [g] using hs
    simpa [g, he] using hf p
  obtain ⟨d,v,he,ho⟩ := Factorial.factorByOrders R hd K g hg z hz
  have hdiv (p : DivPrime R) : (m : ℤ) ∣ d.erase s p := by
    by_cases h : p = s
    · simp [h]
    rw [Finsupp.erase_ne h]
    exact hh p h _ (hg p) _ ((ho p _).mp rfl)
  obtain ⟨b,hb⟩ := prod_power (fun p => algebraMap R K (g p)) _ m hdiv
  refine ⟨d s,v,b,?_,by simpa [g] using (ho s _).mp rfl⟩
  rw [he, ← d.mul_prod_erase' s _ (fun _ => zpow_zero _), hb, ← mul_assoc]
  simp [g]

end Factor

open Specs.GeoVolumeTwo.EtaDvrCover

lemma rootValue {R L : CommRingCat.{u}} (m : ℕ) (h : R) (φ : R ⟶ L)
    (b : Spec L ⟶ Spec (.of (AdjoinRoot (Polynomial.X ^ m - Polynomial.C h))))
    (hb : b ≫ rootMap (R := R) m h = Spec.map φ) :
    ∃ w : L, w ^ m = φ.hom h := by
  obtain ⟨g,rfl⟩ := Spec.map_surjective b
  unfold rootMap at hb
  rw [← Spec.map_comp] at hb
  let P := Polynomial.X ^ m - Polynomial.C h
  have he : AdjoinRoot.root P ^ m = algebraMap R (AdjoinRoot P) h := by
    simpa [P, sub_eq_zero] using AdjoinRoot.eval₂_root P
  refine ⟨g.hom (AdjoinRoot.root P), ?_⟩
  rw [← map_pow, he]
  exact ConcreteCategory.congr_hom (Spec.map_injective hb) h

lemma etaleDvr {R S : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S]
    [Algebra.FormallyUnramified R S] [Module.Flat R S] :
    ∃ _ : IsDomain S, IsDiscreteValuationRing S := by
  have hd := IsDiscreteValuationRing.ringKrullDim_eq_one R
  have hr := (RegDepth.dimensionOne R hd).2.mpr inferInstance
  have hfield : IsField (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
    Algebra.FormallyUnramified.isField_quotient_map_maximalIdeal
  let := hfield.toField
  have hs := CommutativeAlgebraNotes.isRegularLocalRing_of_flatLocal_of_regularClosedFiber
    R S hr (by infer_instance)
  have he : ringKrullDim S = 1 := by
    rw [(AdvCommAlg.CohenMacaulay.SerreFlatTransfer.flatLocal_ring_formulas R S).1,
      ringKrullDim_eq_zero_of_isField hfield, add_zero, hd]
  have hdom := (Factorial.factorial S (he.le.trans one_le_two)).1
  exact ⟨hdom, (RegDepth.dimensionOne S he).2.mp hs⟩

lemma equationRoot {X T : Scheme.{u}} [IsIntegral X] {p : T ⟶ X} {m : ℕ}
    {h : X.functionField} (he : equation p m h) (y : T)
    [IsDomain (T.presheaf.stalk y)]
    (hi : Function.Injective (p.stalkMap y).hom) :
    let S := T.presheaf.stalk y
    let g := (algebraMap S (FractionRing S)).comp (p.stalkMap y).hom
    ∃ w : FractionRing S, w ^ m =
      IsFractionRing.lift (K := (X.functionField : Type u))
        (g := g) ((IsFractionRing.injective S _).comp hi) h := by
  obtain ⟨a,ha⟩ := he
  let S := T.presheaf.stalk y
  let ι := CommRingCat.ofHom (algebraMap S (FractionRing S))
  let φ : X.functionField ⟶ CommRingCat.of (FractionRing S) :=
    CommRingCat.ofHom (IsFractionRing.lift (K := (X.functionField : Type u))
      (g := (algebraMap S (FractionRing S)).comp (p.stalkMap y).hom)
      ((IsFractionRing.injective S _).comp hi))
  let k := Spec.map ι ≫ T.fromSpecStalk y
  have hw : Spec.map φ ≫ X.fromSpecStalk (genericPoint X) = k ≫ p := by
    have hs := (genericPoint_spec X).specializes (Set.mem_univ (p y))
    have hc : X.presheaf.stalkSpecializes hs ≫ φ = p.stalkMap y ≫ ι := by
      ext x
      exact IsFractionRing.lift_algebraMap (K := (X.functionField : Type u))
        (g := (algebraMap S (FractionRing S)).comp (p.stalkMap y).hom)
        ((IsFractionRing.injective S _).comp hi) x
    rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk hs, ← Category.assoc,
      ← Spec.map_comp, hc, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact (Category.assoc _ _ _).symm
  exact rootValue m h φ _ (ha.lift_fst _ _ hw)

lemma fraction_open (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))) := by
  obtain ⟨π,hπ⟩ := Submodule.IsPrincipal.principal (maximalIdeal A)
  have hp : π ≠ 0 := by
    intro he
    apply IsDiscreteValuationRing.not_a_field' (R := A)
    simpa [he] using hπ
  let K := FractionRing A
  have hi := IsFractionRing.injective A K
  have hn := (map_ne_zero_iff _ hi).mpr hp
  have : IsLocalization.Away π K := by
    refine IsLocalization.Away.mk _ (isUnit_iff_ne_zero.mpr hn) (fun z => ?_)
      (fun a b h => ⟨0, by rw [hi h]⟩)
    by_cases hz : z = 0
    · exact ⟨0,0,by simp [hz]⟩
    obtain ⟨a,⟨v,hv⟩,_⟩ := RegDepth.uniqueOrder A
      (IsDiscreteValuationRing.ringKrullDim_eq_one A) K π hπ z hz
    refine ⟨(-a).toNat,v.val * π ^ a.toNat,?_⟩
    rw [hv, map_mul, map_pow, mul_assoc, ← zpow_natCast, ← zpow_add₀ hn,
      show a + ((-a).toNat : ℤ) = a.toNat by omega, zpow_natCast]
  exact IsOpenImmersion.of_isLocalization π

lemma localPower {X T : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian T]
    {p : T ⟶ X} [Etale p] {m : ℕ} {h : X.functionField} (hz : h ≠ 0)
    (he : equation p m h) (y : T) [IsDiscreteValuationRing (X.presheaf.stalk (p y))] :
    ∃ (v : (X.presheaf.stalk (p y))ˣ) (b : X.functionField),
      h = algebraMap (X.presheaf.stalk (p y)) X.functionField v.val * b ^ m := by
  let R := X.presheaf.stalk (p y)
  let S := T.presheaf.stalk y
  let K := X.functionField
  let := (p.stalkMap y).hom.toAlgebra
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (p.stalkMap y).hom)
  have : Algebra.EssFiniteType R S := RingHom.essFiniteType_algebraMap.mp
    (LocallyOfFiniteType.stalkMap p y)
  have : Algebra.FormallyUnramified R S := RingHom.formallyUnramified_algebraMap.mp
    (FormallyUnramified.stalkMap p y)
  have : Module.Flat R S := RingHom.flat_algebraMap_iff.mp (Flat.stalkMap p y)
  obtain ⟨hdom,hdvr⟩ := etaleDvr (R := R) (S := S)
  have hi : Function.Injective (p.stalkMap y).hom := FaithfulSMul.algebraMap_injective R S
  obtain ⟨w,hw⟩ := equationRoot he y hi
  obtain ⟨π,hπ⟩ := Submodule.IsPrincipal.principal (maximalIdeal R)
  obtain ⟨a,⟨v,hv⟩,_⟩ := RegDepth.uniqueOrder R
    (IsDiscreteValuationRing.ringKrullDim_eq_one R) K π hπ h hz
  have hs : maximalIdeal S = Ideal.span {algebraMap R S π} := by
    rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := R), hπ,
      Ideal.map_span, Set.image_singleton]
  rw [hv, map_mul, map_zpow₀, IsFractionRing.lift_algebraMap,
    IsFractionRing.lift_algebraMap] at hw
  obtain ⟨n,hn⟩ := order_dvd_of_power _ hs (Units.map (algebraMap R S).toMonoidHom v) a m w hw
  exact ⟨v,algebraMap R K π ^ n,by
    rw [hv, hn, mul_comm (m : ℤ), zpow_mul, zpow_natCast]⟩

/-- Horizontal points are the points in the image of the generic fibre. -/
theorem horizontal (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (X : Scheme.{u}) [IsIntegral X] (f : X ⟶ Spec (.of A))
    [SmoothOfRelativeDimension 1 f] [IsLocallyNoetherian X]
    (Y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))))).Etale)
    [Surjective Y.hom] (m : ℕ) (h : X.functionField) (hz : h ≠ 0)
    (he : equation (Y.hom ≫ pullback.fst _ _) m h) (x : X)
    (hx : Order.coheight x = 1)
    (hj : x ∈ Set.range (pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))))) :
    (m : ℤ) ∣ Scheme.ord h x := by
  have := fraction_open A
  let p := Y.hom ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))))
  have : Etale p := by unfold p; infer_instance
  have : IsLocallyNoetherian ((𝟭 Scheme).obj Y.left) := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨z,hz'⟩ := hj
  obtain ⟨y,hy⟩ := Y.hom.surjective z
  have hxy : p y = x := by subst z; exact hz'
  rw [← hxy] at hx ⊢
  have hd : ringKrullDim (X.presheaf.stalk (p y)) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, hx]; rfl
  have hr := (regular A X f (p y)).1
  have := (RegDepth.dimensionOne _ hd).2.mp hr
  obtain ⟨v,b,hv⟩ := localPower (p := p) hz he y
  rw [hv]
  exact schemeOrder_dvd _ hx m v b

/-- An integral root in the fraction field of a normal stalk is regular.
This permits specialization even if the original rational generator has a pole. -/
lemma specializeRoot {S F L : Type u} [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [Field F] [Algebra S F] [IsFractionRing S F] [Field L] (e : S →+* L)
    [IsLocalHom e] (v π : S) (hp : e π ≠ 0) (a : ℤ) (m : ℕ) (hm : 0 < m)
    (w : F) (hw : w ^ m = algebraMap S F v * (algebraMap S F π) ^ a) :
    ∃ z : L, z ^ m = e v * (e π) ^ a := by
  have hu : IsUnit π := isUnit_of_map_unit e π (isUnit_iff_ne_zero.mpr hp)
  have eq {B : Type u} [Field B] (i : S →+* B) :
      i (v * (hu.unit ^ a).val) = i v * i π ^ a := by
    rw [map_mul]
    change i v * ((Units.map i.toMonoidHom) (hu.unit ^ a)).val = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  rw [← eq (algebraMap S F)] at hw
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := S) hm (x := w) (by rw [hw]; exact isIntegral_algebraMap)
  have he := IsFractionRing.injective S F (show algebraMap S F (z ^ m) = _ by
    rw [map_pow, hz]; exact hw : algebraMap S F (z ^ m) =
      algebraMap S F (v * (hu.unit ^ a).val))
  exact ⟨e z, by rw [← map_pow, he, eq]⟩

lemma splitOrder (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {X T : Scheme.{u}} [IsIntegral X] (p : T ⟶ X) [Etale p]
    (σ : Spec (.of A) ⟶ X) (t : Spec (.of (FractionRing A)) ⟶ T)
    (ht : t ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ σ)
    [IsDomain (T.presheaf.stalk (t (closedPoint (FractionRing A))))]
    [IsIntegrallyClosed (T.presheaf.stalk (t (closedPoint (FractionRing A))))]
    (m : ℕ) (hm : 0 < m) (h : X.functionField) (hz : h ≠ 0) (he : equation p m h)
    (π : A) (hπ : maximalIdeal A = Ideal.span {π})
    (r : X.presheaf.stalk (σ (closedPoint A))) (hr : (Scheme.stalkClosedPointTo σ).hom r = π)
    (v : (X.presheaf.stalk (σ (closedPoint A)))ˣ) (a : ℤ) (b : X.functionField)
    (n : ℤ) (hb : h ^ n = algebraMap (X.presheaf.stalk (σ (closedPoint A))) X.functionField v.val *
      (algebraMap (X.presheaf.stalk (σ (closedPoint A))) X.functionField r) ^ a * b ^ m) :
    (m : ℤ) ∣ a := by
  let L := FractionRing A
  let y := t (closedPoint L)
  let x := σ (closedPoint A)
  let i := CommRingCat.ofHom (algebraMap A L)
  have hs : p y ⤳ x := by
    change (t ≫ p) (closedPoint L) ⤳ x
    rw [ht]
    exact (specializes_closedPoint ((Spec.map i) (closedPoint L))).map σ.continuous
  let S := T.presheaf.stalk y
  let R := X.presheaf.stalk (p y)
  let g := X.presheaf.stalkSpecializes hs ≫ p.stalkMap y
  let e := Scheme.stalkClosedPointTo t
  let d := Scheme.stalkClosedPointTo σ
  have hc : g ≫ e = d ≫ i := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk x)).mp
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
    rw [Spec.map_comp d i, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc]
    unfold d e
    rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact ht
  have eval (z : X.presheaf.stalk x) : e.hom (g.hom z) = algebraMap A L (d.hom z) :=
    ConcreteCategory.congr_hom hc z
  have hp : e.hom (g.hom r) ≠ 0 := by
    rw [eval, show d.hom r = π from hr, map_ne_zero_iff _ (IsFractionRing.injective A L)]
    intro hn
    apply IsDiscreteValuationRing.not_a_field' (R := A)
    rw [hπ, hn, Ideal.span_singleton_eq_bot.mpr rfl]
  let := (p.stalkMap y).hom.toAlgebra
  have : Module.Flat R S := RingHom.flat_algebraMap_iff.mp (Flat.stalkMap p y)
  have hi : Function.Injective (p.stalkMap y).hom := FaithfulSMul.algebraMap_injective R S
  obtain ⟨w,hw⟩ := equationRoot he y hi
  let F := FractionRing S
  let φ : X.functionField →+* F := IsFractionRing.lift
    (g := (algebraMap S F).comp (p.stalkMap y).hom) ((IsFractionRing.injective S _).comp hi)
  change w ^ m = φ h at hw
  have lift (z : X.presheaf.stalk x) :
      φ (algebraMap (X.presheaf.stalk x) X.functionField z) = algebraMap S F (g.hom z) := by
    have hcomp : algebraMap R X.functionField ((X.presheaf.stalkSpecializes hs).hom z) =
        algebraMap (X.presheaf.stalk x) X.functionField z := by
      change (X.presheaf.stalkSpecializes hs ≫ X.presheaf.stalkSpecializes
        ((genericPoint_spec X).specializes (Set.mem_univ (p y)))) z = _
      rw [TopCat.Presheaf.stalkSpecializes_comp]
      rfl
    rw [← hcomp]
    unfold φ
    rw [IsFractionRing.lift_algebraMap]
    rfl
  have hn : φ b ^ m ≠ 0 := by
    rw [← map_pow, map_ne_zero_iff _ φ.injective]
    exact right_ne_zero_of_mul (hb ▸ zpow_ne_zero n hz)
  have hw' : (w ^ n) ^ m = φ (h ^ n) := by
    rw [map_zpow₀, ← hw, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm n]
  rw [hb,map_mul,map_mul,map_zpow₀,lift,lift,map_pow] at hw'
  obtain ⟨z,hz'⟩ := specializeRoot e.hom (g.hom v.val) (g.hom r) hp a m hm (w ^ n / φ b)
    (by rw [div_pow, hw', mul_div_cancel_right₀ _ hn])
  rw [eval,eval,show d.hom r = π from hr] at hz'
  exact order_dvd_of_power π hπ (Units.map d.hom.toMonoidHom v) a m z hz'

section Roots
open Polynomial
lemma rootFiniteEtale {R : CommRingCat.{u}} (v : Rˣ) (m : ℕ) (hm : 0 < m)
    (hu : IsUnit (m : R)) :
    IsFinite (rootMap (R := R) m v.val) ∧ Etale (rootMap (R := R) m v.val) := by
  let f := Polynomial.X ^ m - C v.val
  have hf : f.Monic := monic_X_pow_sub_C _ hm.ne'
  obtain ⟨a,b,h⟩ := separable_X_pow_sub_C_unit v hu
  let P : StandardEtalePair R := ⟨f,hf,1,b,a,0,by
    rw [pow_zero, mul_comm, mul_comm f, add_comm]; exact h⟩
  let t := AdjoinRoot.mk f P.g
  have ht : IsUnit t := by simp [t,P]
  let e : AdjoinRoot f ≃ₐ[AdjoinRoot f] Localization.Away t := IsLocalization.atUnits _ (.powers t)
    (by rintro _ ⟨n,rfl⟩; exact ht.pow n)
  have : Algebra.Etale R (AdjoinRoot f) :=
    Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans (e.restrictScalars R).symm)
  unfold rootMap
  rw [IsFinite.SpecMap_iff, HasRingHomProperty.Spec_iff (P := @Etale)]
  exact ⟨RingHom.finite_algebraMap.mpr hf.finite_adjoinRoot, RingHom.etale_algebraMap.mpr this⟩

abbrev rootRing {R : CommRingCat.{u}} (m : ℕ) (v : R) :=
  CommRingCat.of (AdjoinRoot (Polynomial.X ^ m - C v))
abbrev rootIncl {R : CommRingCat.{u}} (m : ℕ) (v : R) : R ⟶ rootRing (R := R) m v :=
  CommRingCat.ofHom (algebraMap R (AdjoinRoot (Polynomial.X ^ m - C v)))
abbrev generator {R : CommRingCat.{u}} (m : ℕ) (v : R) : rootRing (R := R) m v :=
  AdjoinRoot.root _
variable {R K D : CommRingCat.{u}}
lemma generator_pow (m : ℕ) (v : R) :
    generator (R := R) m v ^ m = (rootIncl (R := R) m v).hom v := by
  let P := Polynomial.X ^ m - C v
  change AdjoinRoot.root P ^ m = algebraMap R (AdjoinRoot P) v
  simpa [P,sub_eq_zero] using AdjoinRoot.eval₂_root P

lemma rootLift (m : ℕ) (v : R) (j : R ⟶ D) (z : D) (hz : z ^ m = j.hom v) :
    ∃ l : rootRing (R := R) m v ⟶ D,
      rootIncl (R := R) m v ≫ l = j ∧ l.hom (generator (R := R) m v) = z := by
  have he : eval₂ j.hom z (Polynomial.X ^ m - C v) = 0 := by simp [hz]
  exact ⟨CommRingCat.ofHom (AdjoinRoot.lift j.hom z he),
    CommRingCat.hom_ext (AdjoinRoot.lift_comp_of he), AdjoinRoot.lift_root he⟩

lemma rootExt (m : ℕ) (v : R) (l l' : rootRing (R := R) m v ⟶ D)
    (h : rootIncl (R := R) m v ≫ l = rootIncl (R := R) m v ≫ l')
    (e : l.hom (generator (R := R) m v) = l'.hom (generator (R := R) m v)) :
    l = l' :=
  CommRingCat.hom_ext (AdjoinRoot.ringHom_ext (congrArg CommRingCat.Hom.hom h) e)

lemma rootChange (m : ℕ) (v : R) (i : R ⟶ K) (b : Kˣ) (h : K)
    (he : h = i.hom v * b.val ^ m) :
    ∃ l : Spec (rootRing (R := K) m h) ⟶ Spec (rootRing (R := R) m v),
      IsPullback (rootMap (R := K) m h) l (Spec.map i) (rootMap (R := R) m v) := by
  let j := rootIncl (R := K) m h
  let r := rootIncl (R := R) m v
  let w := generator (R := K) m h
  let z := generator (R := R) m v
  have hw : (w * j.hom (↑b⁻¹)) ^ m = (i ≫ j).hom v := by
    rw [mul_pow, generator_pow, ← map_pow]
    change j.hom h * _ = j.hom (i.hom v)
    rw [← map_mul]
    congr 1
    conv => lhs; lhs; rw [he]
    rw [mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  obtain ⟨l,hl,hlz⟩ := rootLift m v (i ≫ j) _ hw
  change r ≫ l = _ at hl
  change l.hom z = _ at hlz
  have aux {D : CommRingCat.{u}} (a : K ⟶ D) (c : rootRing (R := R) m v ⟶ D)
      (e : i ≫ a = r ≫ c) : ∃ d : rootRing (R := K) m h ⟶ D,
        j ≫ d = a ∧ l ≫ d = c := by
    have hp : (c.hom z * a.hom b.val) ^ m = a.hom h := by
      rw [mul_pow, ← map_pow, generator_pow, ← map_pow, he, map_mul]
      exact congrArg (· * a.hom (b.val ^ m)) (ConcreteCategory.congr_hom e.symm v)
    obtain ⟨d,hd,hdw⟩ := rootLift m h a _ hp
    change j ≫ d = _ at hd
    change d.hom w = _ at hdw
    refine ⟨d,hd,rootExt _ _ _ _ ?_ ?_⟩
    · rw [← Category.assoc, hl, Category.assoc, hd,e]
    change d.hom (l.hom z) = c.hom z
    rw [hlz, map_mul, hdw, show d.hom (j.hom _) = _ from
      ConcreteCategory.congr_hom hd (↑b⁻¹), mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  refine ⟨Spec.map l,isPullback_SpecMap_of_isPushout i r j l
    ⟨⟨hl.symm⟩,⟨PushoutCocone.IsColimit.mk _ (fun s => (aux s.inl s.inr s.condition).choose)
      (fun s => (aux s.inl s.inr s.condition).choose_spec.1)
      (fun s => (aux s.inl s.inr s.condition).choose_spec.2) ?_⟩⟩⟩
  intro s d hd hd'
  let d' := (aux s.inl s.inr s.condition).choose
  obtain ⟨hd₂,hd₂'⟩ := (aux s.inl s.inr s.condition).choose_spec
  have h₁ : j ≫ d = j ≫ d' := hd.trans hd₂.symm
  have h₂ : l ≫ d = l ≫ d' := hd'.trans hd₂'.symm
  refine rootExt _ _ d d' h₁ ?_
  have h₃ : d.hom (l.hom z) = d'.hom (l.hom z) := ConcreteCategory.congr_hom h₂ z
  rw [hlz,map_mul,map_mul,show d.hom (j.hom _) = d'.hom (j.hom _) from
    ConcreteCategory.congr_hom h₁ (↑b⁻¹)] at h₃
  exact ((b⁻¹).isUnit.map j.hom |>.map d'.hom).mul_left_inj.mp h₃

end Roots

section Comparison
open GeoVolumeTwo.EtaNormalCover
variable {X T D H Z : Scheme.{u}} (j : D ⟶ X) [QuasiCompact j] [QuasiSeparated j]
  [IsIso j.fromNormalization] (q : H ⟶ D)

/-- A map on the generic fibre to an integral X-scheme extends uniquely
along a smooth source over X. -/
lemma extendMap (a : H ⟶ T) (p : T ⟶ X) [Smooth p] (ha : IsPullback q a j p)
    (b : H ⟶ Z) (g : Z ⟶ X) [IsIntegralHom g] (hb : b ≫ g = q ≫ j) :
    ∃! c : T ⟶ Z, c ≫ g = p ∧ a ≫ c = b := by
  let t := pullback.lift b a (hb.trans ha.w)
  obtain ⟨l,⟨hl,hl'⟩,hu⟩ := integralLiftOver j q a p ha (pullback.snd g p)
    t (pullback.lift_snd ..)
  refine ⟨l ≫ pullback.fst _ _,⟨?_,?_⟩,?_⟩
  · rw [Category.assoc,pullback.condition,← Category.assoc,hl,Category.id_comp]
  · rw [← Category.assoc,hl']; exact pullback.lift_fst ..
  rintro c ⟨hc,hc'⟩
  have he : pullback.lift c (𝟙 T) (hc.trans (Category.id_comp _).symm) = l := by
    apply hu
    refine ⟨pullback.lift_snd ..,?_⟩
    apply pullback.hom_ext <;> simp [t,hc']
  rw [← he,pullback.lift_fst]

lemma compareModel (a : H ⟶ T) (p : T ⟶ X) [Etale p] [QuasiCompact p] [QuasiSeparated p]
    (ha : IsPullback q a j p) (b : H ⟶ Z) (g : Z ⟶ X) [Etale g] [IsFinite g]
    (hb : IsPullback q b j g) :
    ∃ d : p.normalization ⟶ Z, IsIso d ∧ d ≫ g = p.fromNormalization := by
  obtain ⟨c,⟨hc,hc'⟩,hu⟩ := extendMap j q a p ha b g hb.w.symm
  let d := p.normalizationDesc c g hc.symm
  have hd : d ≫ g = p.fromNormalization := p.normalizationDesc_comp ..
  have hd' : p.toNormalization ≫ d = c := p.toNormalization_normalizationDesc ..
  obtain ⟨e,⟨he,he'⟩,hv⟩ := extendMap j q b g hb (a ≫ p.toNormalization)
    p.fromNormalization (by rw [Category.assoc, p.toNormalization_fromNormalization, ha.w])
  have h₁ : e ≫ d = 𝟙 Z := by
    obtain ⟨_,_,hw⟩ := extendMap j q b g hb b g hb.w.symm
    exact (hw _ ⟨by rw [Category.assoc,hd,he],by rw [← Category.assoc,he',Category.assoc,hd',hc']⟩).trans
      (hw _ ⟨Category.id_comp _, Category.comp_id _⟩).symm
  have h₂ : d ≫ e = 𝟙 _ := by
    apply Scheme.Hom.normalization.hom_ext p _ _ p.fromNormalization
    · rw [← Category.assoc,hd',Category.comp_id]
      obtain ⟨_,_,hw⟩ := extendMap j q a p ha (a ≫ p.toNormalization)
        p.fromNormalization (by rw [Category.assoc, p.toNormalization_fromNormalization, ha.w])
      exact (hw _ ⟨by rw [Category.assoc,he,hc],by rw [← Category.assoc,hc',he']⟩).trans
        (hw _ ⟨p.toNormalization_fromNormalization,rfl⟩).symm
    · rw [Category.assoc,he,hd]
    · exact Category.id_comp _
  exact ⟨d,⟨e,h₂,h₁⟩,hd⟩
end Comparison

section Restrict
open GeoVolumeTwo.EtaNormalCover
variable {X T D H Z U : Scheme.{u}} (j : D ⟶ X) [QuasiCompact j] [QuasiSeparated j]
  [IsIso j.fromNormalization] (u : U ⟶ X) [IsOpenImmersion u]
  (k : D ⟶ U) [QuasiCompact k] [QuasiSeparated k]

lemma normalOpen (hk : k ≫ u = j) : IsIso k.fromNormalization := by
  have ht : IsPullback (𝟙 D) k j u := .of_horiz_isIso_mono ⟨by simp [hk]⟩
  obtain ⟨c,⟨hc,hc'⟩,_⟩ := integralLiftOver j _ _ u ht k.fromNormalization k.toNormalization
    k.toNormalization_fromNormalization
  refine ⟨c,?_,hc⟩
  apply Scheme.Hom.normalization.hom_ext k _ _ k.fromNormalization
  · rw [← Category.assoc,k.toNormalization_fromNormalization,hc',Category.comp_id]
  · rw [Category.assoc,hc,Category.comp_id]
  · exact Category.id_comp _

lemma restrictComparison (hk : k ≫ u = j) (q : H ⟶ D)
    (a : H ⟶ T) (p : T ⟶ X) [Etale p] [QuasiCompact p] [QuasiSeparated p]
    (ha : IsPullback q a j p) (b : H ⟶ Z) (g : Z ⟶ U) [Etale g] [IsFinite g]
    (hb : IsPullback q b k g) :
    ∃ l : Z ⟶ p.normalization, IsPullback g l u p.fromNormalization := by
  have := normalOpen j u k hk
  have ht : IsPullback q a (k ≫ u) p := by rwa [hk]
  have h' := ht.of_bot' (IsPullback.of_hasPullback p u).flip
  obtain ⟨d,⟨hi,hd⟩⟩ := compareModel k q _ (pullback.snd p u) h' b g hb
  let e := inv d ≫ p.normalizationPullback u
  have h : e ≫ pullback.snd _ _ = g := by
    unfold e
    rw [Category.assoc, p.normalizationPullback_snd, ← hd,
      IsIso.inv_hom_id_assoc]
  refine ⟨e ≫ pullback.fst _ _,IsPullback.flip ?_⟩
  exact IsPullback.of_iso_pullback ⟨by rw [Category.assoc,pullback.condition,← Category.assoc,h]⟩
    (asIso e) rfl h
end Restrict

lemma representUnit {X : Scheme.{u}} (x : X) (v : (X.presheaf.stalk x)ˣ) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hx : x ∈ U) (w : Γ(X,U)ˣ),
      X.presheaf.germ U x hx w.val = v.val := by
  obtain ⟨V,hV,g,hg⟩ := X.presheaf.exists_germ_eq v.val
  obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hV V.isOpen
  let gA : Γ(X, A) := X.presheaf.map (homOfLE hAV).op g
  have he : X.presheaf.germ A x hxA gA = v.val := by
    simp only [← hg, ← X.presheaf.germ_res_apply (homOfLE hAV) x hxA g, gA]
    rfl
  have hx : x ∈ X.basicOpen gA := by
    rw [Scheme.mem_basicOpen X gA x hxA, he]
    exact v.isUnit
  refine ⟨X.basicOpen gA,hA.basicOpen gA,hx,(X.toRingedSpace.isUnit_res_basicOpen gA).unit,?_⟩
  change X.presheaf.germ _ x hx (X.presheaf.map (X.basicOpen_le gA).hom.op gA) = _
  rw [X.presheaf.germ_res_apply]
  exact he

lemma etaleOpen {X Y U Z : Scheme.{u}} (f : Y ⟶ X) (u : U ⟶ X) [IsOpenImmersion u]
    (g : Z ⟶ U) [Etale g] (a : Z ⟶ Y) (ha : IsPullback g a u f) :
    Etale (f ∣_ u.opensRange) := by
  apply ((show MorphismProperty Scheme.{u} from @Etale).arrow_mk_iso_iff
    (morphismRestrictOpensRange f u)).mpr
  rw [← ha.flip.isoPullback_inv_snd]
  infer_instance

open SchemeFoundations.NormalizationDominantFactorization

lemma fromLocalPower {X T : Scheme.{u}} [IsIntegral X] (hn : X.IsNormal)
    (p : T ⟶ X) [Etale p] [QuasiCompact p] [QuasiSeparated p]
    (m : ℕ) (hm : 0 < m) (hu : ∀ U : X.Opens, IsUnit (m : Γ(X,U)))
    (h : X.functionField) (hz : h ≠ 0) (he : equation p m h) (x : X)
    (v : (X.presheaf.stalk x)ˣ) (b : X.functionField)
    (hb : h = algebraMap (X.presheaf.stalk x) X.functionField v.val * b ^ m) :
    (∃ U : X.Opens, x ∈ U ∧ Etale (p.fromNormalization ∣_ U)) ∧
    ∃ a : Spec (rootRing (R := X.presheaf.stalk x) m v.val) ⟶ p.normalization,
      IsPullback (rootMap (R := X.presheaf.stalk x) m v.val) a
        (X.fromSpecStalk x) p.fromNormalization := by
  obtain ⟨U,hU,hx,w,hw⟩ := representUnit x v
  let i := X.presheaf.germ U x hx
  let j := X.fromSpecStalk (genericPoint X)
  let ρ := X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ x))
  let k := Spec.map (i ≫ ρ)
  have hix : Spec.map i ≫ hU.fromSpec = X.fromSpecStalk x :=
    hU.fromSpecStalk_eq_fromSpecStalk hx
  have hk : k ≫ hU.fromSpec = j := by
    unfold k
    rw [Spec.map_comp, Category.assoc,hix]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk _
  have nb : b ≠ 0 := fun e => hz (by rw [hb,e,zero_pow hm.ne',mul_zero])
  have h' : h = (i ≫ ρ).hom w.val * (Units.mk0 b nb).val ^ m := by
    change h = algebraMap (X.presheaf.stalk x) X.functionField
      (X.presheaf.germ U x hx w.val) * b ^ m
    rw [hw,hb]
  obtain ⟨l,hl⟩ := rootChange m w.val (i ≫ ρ) (Units.mk0 b nb) h h'
  obtain ⟨hf,het⟩ := rootFiniteEtale (R := Γ(X,U)) w m hm (hu U)
  obtain ⟨a,ha⟩ := he
  have : IsIso j.fromNormalization := isIso_fromNormalization_of_isNormal hn
  obtain ⟨d,hd⟩ := restrictComparison j hU.fromSpec k hk _ a p ha l _ hl
  refine ⟨⟨_,by rw [hU.opensRange_fromSpec]; exact hx, etaleOpen _ _ _ _ hd⟩,?_⟩
  obtain ⟨c,hc⟩ := rootChange m w.val i 1 v.val (by simp [i, hw])
  exact ⟨c ≫ d,by rw [← hix]; exact hc.paste_vert hd⟩
open SchemeFoundations.DivisorSpecs SchemeFoundations.CartierWeilSpecs
open SchemeFoundations.CartierAndWeilDivisors (principalWeil)
open private exists_weil_equation equationClass_eq_of_ord_eq unitOrder
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
section Divisor
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

lemma orderPower (x : X) (b : X.functionFieldˣ) (n : ℤ) :
    Scheme.ord (b ^ n).val x = n * Scheme.ord b.val x := by
  change (unitOrder x (b ^ n)).toAdd = n * (unitOrder x b).toAdd
  rw [map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_id]

lemma powerFromOrders (hn : X.IsNormal) (hf : LocallyFactorial X)
    (m : ℕ) (h : X.functionFieldˣ) (ho : ∀ y : X, (m : ℤ) ∣ Scheme.ord h.val y)
    (x : X) : ∃ (v : (X.presheaf.stalk x)ˣ) (b : X.functionField),
      h.val = algebraMap (X.presheaf.stalk x) X.functionField v.val * b ^ m := by
  let D := principalWeil X (Additive.ofMul h)
  let W : WeilDiv X := ⟨Function.locallyFinsuppWithin.mapRange
    (fun n : ℤ => n / m) (by simp) D.val, by
      intro y hy
      apply D.property
      intro hzero
      apply hy
      change D.val y / (m : ℤ) = 0
      rw [hzero, Int.zero_ediv]⟩
  obtain ⟨U,hx,b,hb⟩ := exists_weil_equation hn hf W x
  have he : equationClass x h = equationClass x (b ^ (m : ℤ)) := by
    apply equationClass_eq_of_ord_eq hn hx
    intro y
    rw [orderPower, hb y]
    change Scheme.ord h.val y.val = (m : ℤ) * (Scheme.ord h.val y.val / m)
    exact (Int.mul_ediv_cancel' (ho _)).symm
  have eq : equationClass x (h / b ^ (m : ℤ)) = 1 := by rw [map_div, he, div_self']
  obtain ⟨v,hv⟩ := (QuotientGroup.eq_one_iff (N := localUnits X x) _).mp eq
  refine ⟨v,b.val,?_⟩
  have e := congrArg Units.val (div_eq_iff_eq_mul.mp hv.symm)
  rw [zpow_natCast,Units.val_mul,Units.val_pow_eq_pow_val] at e
  exact e
end Divisor
section Vertical
variable (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of A))
  (σ : Spec (.of A) ⟶ X) (hσ : σ ≫ f = 𝟙 _)

local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))

omit [IsDiscreteValuationRing A] [IsIntegral X] in
lemma generic_range (x : X) (hx : (f x).asIdeal = ⊥) :
    x ∈ Set.range (pullback.fst f η) := by
  rw [Scheme.Pullback.range_fst]
  refine ⟨(⊥ : PrimeSpectrum (FractionRing A)),PrimeSpectrum.ext ?_⟩
  rw [Spec.map_apply,PrimeSpectrum.comap_asIdeal,PrimeSpectrum.asIdeal_bot,hx]
  exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective A _)

include hσ in
lemma unique_vertical [IrreducibleSpace (f.fiber (closedPoint A))] :
    ∃ s : X, ∀ x : X, Order.coheight x = 1 → (f x).asIdeal ≠ ⊥ → x = s := by
  let c : Spec (.of A) := closedPoint A
  let s := f.fiberι c (genericPoint (f.fiber c))
  have hs : f s = c := by
    have h : s ∈ Set.range (f.fiberι c) := ⟨_,rfl⟩
    rw [f.range_fiberι] at h
    exact h
  have hn : ¬ IsMax s := by
    intro hm
    let z : Spec (.of A) := (⊥ : PrimeSpectrum A)
    have hle : σ z ≤ s := le_trans (Scheme.le_iff_specializes.mpr ((genericPoint_spec X).specializes (Set.mem_univ (σ z)))) (hm (Scheme.le_iff_specializes.mpr
      ((genericPoint_spec X).specializes (Set.mem_univ s))))
    have he : c ⤳ z := by
      have hh : f s ⤳ f (σ z) := (Scheme.le_iff_specializes.mp hle).map f.continuous
      rwa [hs, ← Scheme.Hom.comp_apply, hσ] at hh
    have hle' : (closedPoint A : PrimeSpectrum A) ≤ (⊥ : PrimeSpectrum A) :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr he
    exact IsDiscreteValuationRing.not_a_field' (R := A) (le_bot_iff.mp hle')
  refine ⟨s,fun x hx hv => ?_⟩
  have hf : f x = c := PrimeSpectrum.ext (eq_maximalIdeal ((f x).isPrime.isMaximal hv))
  obtain ⟨y,rfl⟩ := (f.range_fiberι c).ge (show x ∈ f ⁻¹' {c} from hf)
  have hle : f.fiberι c y ≤ s := Scheme.le_iff_specializes.mpr
    (((genericPoint_spec _).specializes (Set.mem_univ y)).map (f.fiberι c).continuous)
  by_contra hne
  have hfin := (Order.coheight_anti hle).trans_lt (hx ▸ (show (1 : ℕ∞) < ⊤ by simp) :
    Order.coheight (f.fiberι c y) < ⊤)
  have ht := (Order.coheight_strictAnti (show f.fiberι c y < s from ⟨hle,fun h => hne ((Scheme.le_iff_specializes.mp h).antisymm (Scheme.le_iff_specializes.mp hle)).eq⟩) hfin).trans_eq hx
  exact hn (Order.coheight_eq_zero.mp (Order.lt_one_iff.mp ht))


omit [IsDiscreteValuationRing A] [IsIntegral X] in
omit [IsDomain A] in
lemma stalkBaseUnit (x : X) (hx : (f x).asIdeal = ⊥) (π : A) (hp : π ≠ 0)
    (φ : CommRingCat.of A ⟶ X.presheaf.stalk x) (hφ : Spec.map φ = X.fromSpecStalk x ≫ f) :
    IsUnit (φ.hom π) := by
  have hc : (Spec.map φ) (closedPoint (X.presheaf.stalk x)) = f x := by
    rw [hφ,Scheme.Hom.comp_apply,Scheme.fromSpecStalk_closedPoint]
  by_contra he
  have h : π ∈ (f x).asIdeal := by
    rw [← hc,Spec.map_apply]
    change φ.hom π ∈ maximalIdeal (X.presheaf.stalk x)
    exact he
  exact hp (by rwa [hx,Ideal.mem_bot] at h)

include hσ in
omit [IsIntegral X] in
lemma baseEval (φ : CommRingCat.of A ⟶ X.presheaf.stalk (σ (closedPoint A)))
    (hφ : Spec.map φ = X.fromSpecStalk (σ (closedPoint A)) ≫ f) (π : A) :
    (Scheme.stalkClosedPointTo σ).hom (φ.hom π) = π := by
  have hd : φ ≫ Scheme.stalkClosedPointTo σ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,hφ,← Category.assoc,Scheme.Spec_stalkClosedPointTo_fromSpecStalk,
      hσ,Spec.map_id]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hd) π

omit [IsDiscreteValuationRing A] in
omit [IsDomain A] in
lemma baseGerm (x : X) (φ : CommRingCat.of A ⟶ X.presheaf.stalk x)
    (hφ : Spec.map φ = X.fromSpecStalk x ≫ f) (ψ : CommRingCat.of A ⟶ X.functionField)
    (hψ : Spec.map ψ = X.fromSpecStalk (genericPoint X) ≫ f) (π : A) :
    algebraMap (X.presheaf.stalk x) X.functionField (φ.hom π) = ψ.hom π := by
  have hg : φ ≫ X.presheaf.stalkSpecializes
      ((genericPoint_spec X).specializes (Set.mem_univ x)) = ψ := by
    apply Spec.map_injective
    rw [Spec.map_comp,hφ,hψ,← Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  exact ConcreteCategory.congr_hom hg π

end Vertical

open private ord_stalkUnit from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison

/-- Cross-multiply the two vertical orders. This avoids having to choose a
normalized local parameter at the generic point of the special fibre. -/
lemma allOrders (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {X T : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (hn : X.IsNormal)
    (hf : LocallyFactorial X) (f : X ⟶ Spec (.of A))
    [IrreducibleSpace (f.fiber (closedPoint A))]
    (p : T ⟶ X) [Etale p] (σ : Spec (.of A) ⟶ X) (hσ : σ ≫ f = 𝟙 _)
    (t : Spec (.of (FractionRing A)) ⟶ T)
    (ht : t ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ σ)
    [IsDomain (T.presheaf.stalk (t (closedPoint (FractionRing A))))]
    [IsIntegrallyClosed (T.presheaf.stalk (t (closedPoint (FractionRing A))))]
    (m : ℕ) (hm : 0 < m) (h : X.functionFieldˣ) (he : equation p m h.val)
    (hh : ∀ x : X, Order.coheight x = 1 → (f x).asIdeal = ⊥ → (m : ℤ) ∣ Scheme.ord h.val x)
    (x : X) : (m : ℤ) ∣ Scheme.ord h.val x := by
  by_cases hx : Order.coheight x = 1
  case neg => simp [Scheme.ord_eq_zero_of_coheight_neq_one hx]
  by_cases hv : (f x).asIdeal = ⊥
  · exact hh x hx hv
  obtain ⟨s,hs⟩ := unique_vertical A f σ hσ
  obtain ⟨π,hπ⟩ := Submodule.IsPrincipal.principal (maximalIdeal A)
  have hp : π ≠ 0 := by
    intro h0
    apply IsDiscreteValuationRing.not_a_field' (R := A)
    simpa [h0] using hπ
  let c := σ (closedPoint A)
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (X.fromSpecStalk c ≫ f)
  obtain ⟨ψ,hψ⟩ := Spec.map_surjective (X.fromSpecStalk (genericPoint X) ≫ f)
  have hr := baseEval A f σ hσ φ hφ π
  have hne : φ.hom π ≠ 0 := fun e => hp (by rw [← hr,e,map_zero])
  have hne' : ψ.hom π ≠ 0 := by
    rw [← baseGerm A f c φ hφ ψ hψ π]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hne
  let P : X.functionFieldˣ := Units.mk0 (ψ.hom π) hne'
  let a := Scheme.ord h.val x
  let n := Scheme.ord P.val x
  have ho (y : X) : (m : ℤ) ∣ Scheme.ord (h ^ n * P ^ (-a)).val y := by
    by_cases hy : Order.coheight y = 1
    case neg => simp [Scheme.ord_eq_zero_of_coheight_neq_one hy]
    rw [Units.val_mul,Scheme.ord_mul (h ^ n).ne_zero (P ^ (-a)).ne_zero,orderPower,orderPower]
    by_cases hgen : (f y).asIdeal = ⊥
    · obtain ⟨ρ,hρ⟩ := Spec.map_surjective (X.fromSpecStalk y ≫ f)
      have hu := stalkBaseUnit A f y hgen π hp ρ hρ
      have hzero : Scheme.ord P.val y = 0 := by
        change Scheme.ord (ψ.hom π) y = 0
        rw [← baseGerm A f y ρ hρ ψ hψ π]
        exact ord_stalkUnit y hu.unit
      rw [hzero,mul_zero,add_zero]
      exact dvd_mul_of_dvd_right (hh y hy hgen) _
    · rw [(hs y hy hgen).trans (hs x hx hv).symm]
      change (m : ℤ) ∣ n * a + -a * n
      rw [neg_mul,mul_comm a,add_neg_cancel]
      exact dvd_zero _
  obtain ⟨v,b,hb⟩ := powerFromOrders hn hf m _ ho c
  apply splitOrder A p σ t ht m hm h.val h.ne_zero he π hπ _ hr v a b n
  rw [Units.val_mul,Units.val_zpow_eq_zpow_val,Units.val_zpow_eq_zpow_val,zpow_neg] at hb
  rw [baseGerm A f c φ hφ ψ hψ π]
  change h.val ^ n = _ * P.val ^ a * b ^ m
  rw [mul_right_comm]
  exact (mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero a P.ne_zero)).mp hb

open GeoVolumeTwo.EtaTorsor GeoVolumeTwo.EtaNormalCover

abbrev Cyclic (m : ℕ) := ULift.{u} (Multiplicative (ZMod m))

def FieldKummer : Prop :=
  ∀ (K : Type u) [Field K] (m : ℕ) (_ : 0 < m) (_ : IsUnit (m : K))
    (ζ : K) (_ : IsPrimitiveRoot ζ m) (Y : (Spec (.of K)).Etale)
    (r : Cyclic.{u} m → (Y ⟶ Y)), SchemeTorsor Y r →
    ∃ (h : K) (_ : h ≠ 0) (a : Spec (rootRing (R := .of K) m h) ⟶ Y.left),
      IsIso a ∧ a ≫ Y.hom = rootMap (R := .of K) m h

lemma genericEquation (fk : FieldKummer.{u}) (A : Type u) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (X : Scheme.{u}) [IsIntegral X] (f : X ⟶ Spec (.of A))
    [Smooth f] (m : ℕ) (hm : 0 < m) (hu : IsUnit (m : A)) (ζ : A) (hζ : IsPrimitiveRoot ζ m)
    (Y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))))).Etale)
    (r : Cyclic.{u} m → (Y ⟶ Y)) (hr : SchemeTorsor Y r) :
    ∃ h : X.functionField, h ≠ 0 ∧ equation (Y.hom ≫ pullback.fst _ _) m h := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))
  let j := pullback.fst f i
  let k := X.fromSpecStalk (genericPoint X)
  have : IsOpenImmersion i := fraction_open A
  have : IsDominant j := genericDominant A f
  have hg : genericPoint X ∈ j.opensRange :=
    ((genericPoint_spec X).mem_open_set_iff j.opensRange.isOpen).mpr
      (by obtain ⟨y⟩ := j.denseRange.nonempty; exact ⟨j y,trivial,y,rfl⟩)
  have hs : Set.range k ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    have he : x = closedPoint X.functionField := Subsingleton.elim (α := PrimeSpectrum X.functionField) _ _
    rw [he]
    exact (show k (closedPoint X.functionField) = genericPoint X from
      Scheme.fromSpecStalk_closedPoint).symm ▸ hg
  let l := IsOpenImmersion.lift j k hs
  have hl : l ≫ j = k := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (l ≫ pullback.snd f i)
  let ψ := φ.hom.comp (algebraMap A (FractionRing A))
  have hi : Function.Injective ψ := φ.hom.injective.comp (IsFractionRing.injective A _)
  have ht := EtaTorsor.pullScheme l (EtaImages.pushCover l) Y r hr
  obtain ⟨h,hz,a,ha,he⟩ := fk X.functionField m hm
    (by simpa using hu.map ψ) (ψ ζ) (hζ.map_of_injective hi) _ _ ht
  change a ≫ pullback.snd Y.hom l = _ at he
  let b := a ≫ pullback.fst Y.hom l
  have hpb : IsPullback (rootMap (R := X.functionField) m h) b l Y.hom :=
    IsPullback.of_iso_pullback ⟨by rw [← he,Category.assoc,← pullback.condition,← Category.assoc]⟩
      ((asIso a) ≪≫ pullbackSymmetry _ _) (by simp [he]) (by simp [b])
  have hsq : IsPullback Y.hom (𝟙 _) j (Y.hom ≫ j) := .of_vert_isIso_mono ⟨by simp⟩
  exact ⟨h,hz,b,by simpa only [Category.comp_id,hl] using hpb.paste_vert hsq⟩

lemma extensionOfFieldKummer (fk : FieldKummer.{u}) :
    Specs.GeoVolumeTwo.EtaDvrCover.extension.{u} := by
  intro A _ _ _ X f _ _ _ _ σ hσ m hu ζ hζ i j Y r hr t ht _ p
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hm : 0 < m := Nat.pos_of_ne_zero fun he => hu.ne_zero (by simp [he])
  have : IsFinite Y.hom := hr.1
  have : Surjective Y.hom := hr.2.1
  have : IsOpenImmersion i := fraction_open A
  have : IsAffineHom j := MorphismProperty.pullback_fst f _ (inferInstance : IsAffineHom i)
  have : Etale p := by unfold p j; infer_instance
  have : QuasiCompact p := by unfold p; infer_instance
  have : QuasiSeparated p := by unfold p; infer_instance
  obtain ⟨hi,hn⟩ := total A X f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hf : LocallyFactorial X := by
    intro x
    obtain ⟨hreg,hd⟩ := regular A X f x
    exact (Factorial.factorial _ hd).2
  let c : Spec (.of A) := closedPoint A
  have : IsIntegral (f.fiber c) :=
    (total ((Spec (.of A)).residueField c) _ (pullback.snd f ((Spec (.of A)).fromSpecResidueField c))).1
  have : Smooth (p ≫ f) := inferInstance
  have hy := (smoothLocal A _ (p ≫ f) (t (closedPoint (FractionRing A)))).1
  obtain ⟨hd,hn'⟩ := hy
  have units (U : X.Opens) : IsUnit (m : Γ(X,U)) := by
    let l := (Scheme.ΓSpecIso (.of A)).inv ≫ f.appLE ⊤ U (by simp)
    simpa using hu.map l.hom
  have ho (h : X.functionField) (hz : h ≠ 0) (he : equation p m h) :=
    allOrders A hn hf f p σ hσ t ht m hm (Units.mk0 h hz) he
      (fun x hx hg => horizontal A X f Y m h hz he x hx (generic_range A f x hg))
  have eqn := genericEquation fk A X f m hm hu ζ hζ Y r hr
  refine ⟨inferInstance,inferInstance,hi,inferInstance,?_,eqn,?_⟩
  · obtain ⟨h,hz,he⟩ := eqn
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @Etale)
    intro x
    obtain ⟨v,b,hb⟩ := powerFromOrders hn hf m (Units.mk0 h hz) (ho h hz he) x
    exact (fromLocalPower hn p m hm units h hz he x v b hb).1
  · intro h hz he
    refine ⟨fun x _ => ho h hz he x,fun x => ?_⟩
    obtain ⟨v,b,hb⟩ := powerFromOrders hn hf m (Units.mk0 h hz) (ho h hz he) x
    exact ⟨v,b,hb,(fromLocalPower hn p m hm units h hz he x v b hb).2⟩

section KummerAlgebra
variable {K B L : Type u} [Field K] [CommRing B] [Algebra K B] [Field L] [Algebra K L]
  {m : ℕ} [NeZero m]

lemma dimBound [IsSepClosed L] [Algebra.Etale K B] [Module.Finite K B]
    (e : ZMod m ≃ (B →ₐ[K] L)) : Module.finrank K B ≤ m := by
  classical
  let A := L ⊗[K] B
  let d := Algebra.FormallyEtale.equivPiOfIsSepClosed L A
  let f (p : PrimeSpectrum A) : A →ₐ[L] L := (Pi.evalAlgHom L _ p).comp d.toAlgHom
  have hi : Function.Injective f := by
    intro p q he
    obtain ⟨x,hx⟩ := d.surjective (Pi.single p 1)
    have h : d x p = d x q := DFunLike.congr_fun he x
    by_contra hn
    simp [hx,Ne.symm hn] at h
  let g := (AlgHom.liftEquiv K L B L).symm.trans e.symm
  let := Fintype.ofInjective _ (g.injective.comp hi)
  rw [← Module.finrank_baseChange (R := L),d.toLinearEquiv.finrank_eq,Module.finrank_pi]
  simpa [ZMod.card] using Fintype.card_le_of_injective _ (g.injective.comp hi)

lemma eigenGenerator (ζ : K) (hζ : IsPrimitiveRoot ζ m)
    (ρ : ZMod m → B →ₐ[K] B) (τ : B →ₐ[K] B) (hτ : ∀ i, τ.comp (ρ (i+1)) = ρ i)
    (a : B →ₐ[K] L) (hi : Function.Injective (fun i => a.comp (ρ i))) :
    ∃ w : B, a w ≠ 0 ∧ τ w = ζ • w := by
  classical
  let v (b : B) := ∑ i : ZMod m, (ζ ^ i.val) • ρ i b
  have hne : ∃ b, a (v b) ≠ 0 := by
    by_contra! hn
    have hl := (linearIndependent_algHom_toLinearMap K B L).comp _ hi
    have h0 := Fintype.linearIndependent_iff.mp hl (fun i => algebraMap K L (ζ ^ i.val))
    have he : ∑ i : ZMod m, algebraMap K L (ζ ^ i.val) • (a.comp (ρ i)).toLinearMap = 0 := by
      ext b
      simpa [v,LinearMap.sum_apply,Algebra.smul_def] using hn b
    simpa using h0 he 0
  obtain ⟨b,hb⟩ := hne
  refine ⟨v b,hb,?_⟩
  have hpow (n : ℕ) : ζ ^ (n % m) = ζ ^ n := by
    conv => rhs; arg 2; rw [← Nat.mod_add_div n m]
    rw [pow_add,pow_mul,hζ.pow_eq_one,one_pow,mul_one]
  have hsucc (i : ZMod m) : ζ ^ (i+1).val = ζ * ζ ^ i.val := by
    rw [← ZMod.natCast_zmod_val i, ← Nat.cast_add_one, ZMod.val_natCast,hpow,
      ZMod.val_natCast,hpow,pow_succ']
  unfold v
  rw [map_sum,Finset.smul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod m))]
  refine Finset.sum_congr rfl fun i _ => ?_
  change τ (ζ ^ (i+1).val • ρ (i+1) b) = _
  rw [map_smul,hsucc,mul_smul]
  exact congrArg (fun z => ζ • ζ ^ i.val • z) (DFunLike.congr_fun (hτ i) b)

lemma eigenBasis [Module.Finite K B] (ζ : K) (hζ : IsPrimitiveRoot ζ m)
    (τ : B →ₐ[K] B) (a : B →ₐ[K] L) (w : B) (h : a w ≠ 0) (hw : τ w = ζ • w)
    (hd : Module.finrank K B ≤ m) :
    Module.finrank K B = m ∧
    Submodule.span K (Set.range fun i : Fin m => w ^ i.val) = ⊤ ∧
    ∃ z : K, z ≠ 0 ∧ w ^ m = algebraMap K B z := by
  have hp (n : ℕ) : τ (w ^ n) = ζ ^ n • w ^ n := by
    rw [map_pow,hw,smul_pow]
  have hi : LinearIndependent K (fun i : Fin m => w ^ i.val) := by
    refine Module.End.eigenvectors_linearIndependent' τ.toLinearMap (fun i : Fin m => ζ ^ i.val)
      (fun i j e => Fin.ext (hζ.pow_inj i.isLt j.isLt e)) _ ?_
    intro i
    refine ⟨Module.End.mem_eigenspace_iff.mpr (hp _),fun he => ?_⟩
    exact pow_ne_zero i.val h (by rw [← map_pow,he,map_zero])
  have hd' := le_antisymm hd (by simpa using hi.fintype_card_le_finrank)
  have hs := hi.span_eq_top_of_card_eq_finrank (by rw [hd',Fintype.card_fin])
  refine ⟨hd',hs,?_⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (show w ^ m ∈ Submodule.span K (Set.range fun i : Fin m => w ^ i.val)
      from hs.symm ▸ Submodule.mem_top)
  have he : ∑ i : Fin m, (c i * ζ ^ i.val - c i) • w ^ i.val = 0 := by
    simp only [sub_smul,mul_smul,← hp,← map_smul, Finset.sum_sub_distrib,← map_sum,hc]
    rw [hp,hζ.pow_eq_one,one_smul,sub_self]
  have hzero (i : Fin m) (hi0 : i ≠ 0) : c i = 0 := by
    have e := Fintype.linearIndependent_iff.mp hi _ he i
    exact (mul_eq_zero.mp (show c i * (ζ ^ i.val - 1) = 0 by
      rw [mul_sub,mul_one];exact e)).resolve_right (sub_ne_zero.mpr
        (hζ.pow_ne_one_of_pos_of_lt (fun h0 => hi0 (Fin.ext h0)) i.isLt))
  rw [Finset.sum_eq_single 0 (fun i _ hi0 => by rw [hzero i hi0,zero_smul])
    (by simp)] at hc
  have ec : w ^ m = algebraMap K B (c 0) := by simpa [Algebra.smul_def] using hc.symm
  exact ⟨c 0,fun hz => pow_ne_zero m h (by rw [← map_pow,ec,hz,map_zero,map_zero]),ec⟩

open Polynomial in
lemma kummerAlgebra [IsSepClosed L] [Module.Finite K B] [Algebra.Etale K B]
    (ζ : K) (hζ : IsPrimitiveRoot ζ m) (ρ : ZMod m → B →ₐ[K] B)
    (τ : B →ₐ[K] B) (hτ : ∀ i, τ.comp (ρ (i+1)) = ρ i)
    (a : B →ₐ[K] L) (ha : Function.Bijective (fun i => a.comp (ρ i))) :
    ∃ z : K, z ≠ 0 ∧ Nonempty (AdjoinRoot (Polynomial.X ^ m - C z) ≃ₐ[K] B) := by
  obtain ⟨w,h,hw⟩ := eigenGenerator ζ hζ ρ τ hτ a ha.1
  obtain ⟨hd,hs,z,hz,he⟩ := eigenBasis ζ hζ τ a w h hw (dimBound (Equiv.ofBijective _ ha))
  let P := Polynomial.X ^ m - C z
  have hP : P.Monic := monic_X_pow_sub_C _ (NeZero.ne _)
  have : Module.Finite K (AdjoinRoot P) := hP.finite_adjoinRoot
  have hdim : Module.finrank K (AdjoinRoot P) = Module.finrank K B := by
    rw [(AdjoinRoot.powerBasis' hP).finrank,AdjoinRoot.powerBasis'_dim,hd]
    exact natDegree_X_pow_sub_C
  have hroot : P.eval₂ (Algebra.ofId K B |>.toRingHom) w = 0 := by simp [P,he]
  let f := AdjoinRoot.liftAlgHom P (Algebra.ofId K B) w hroot
  have hsur : Function.Surjective f := by
    apply (LinearMap.range_eq_top (f := f.toLinearMap)).mp
    rw [← top_le_iff, ← hs, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    refine ⟨AdjoinRoot.root P ^ i.val,?_⟩
    change f (AdjoinRoot.root P ^ i.val) = w ^ i.val
    rw [map_pow,show f (AdjoinRoot.root P) = w from AdjoinRoot.liftAlgHom_root ..]
  exact ⟨z,hz,⟨AlgEquiv.ofBijective f ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) hdim).mpr hsur,hsur⟩⟩⟩
end KummerAlgebra

section Points
set_option backward.defeqAttrib.useBackward true
open GeoVolumeTwo.EtaTorsor GeoVolumeTwo.Etale
variable {M : Type u} [Group M]
omit [Group M] in
lemma labels {L : Type u} [Field L] (D : Sheets (Spec (.of L)) M) :
    let T := Scheme.Etale.mk (𝟙 (Spec (.of L)))
    Function.Bijective (D.label T) := by
  dsimp only
  let T := Scheme.Etale.mk (𝟙 (Spec (.of L)))
  let x : Spec (.of L) := (⊥ : PrimeSpectrum L)
  refine ⟨fun i j h => D.disjoint i j ((D.t.from T).left x) ((D.t.from T).left x) ?_,?_⟩
  · exact congrArg (fun a : T ⟶ D.G => a.left x) h
  intro a
  have hc : a.left x ∈ ⋃ i, Set.range (D.i i).left := D.cover.symm ▸ Set.mem_univ _
  obtain ⟨i,y,hy⟩ := Set.mem_iUnion.mp hc
  have ht : D.T.hom ≫ (D.t.from T).left = 𝟙 _ := by
    let b : D.T ⟶ T := MorphismProperty.Over.homMk D.T.hom (Category.comp_id _)
    exact congrArg (fun l : D.T ⟶ D.T => l.left) (D.t.hom_ext (b ≫ D.t.from T) (𝟙 _))
  have hw : (D.label T i).left ≫ D.G.hom = 𝟙 _ := MorphismProperty.Over.w _
  have hr : Set.range a.left ⊆ Set.range (D.label T i).left := by
    rintro _ ⟨z,rfl⟩
    have hz : z = x := Subsingleton.elim (α := PrimeSpectrum L) _ _
    rw [hz,← hy]
    refine ⟨D.T.hom y,?_⟩
    have he : (D.t.from T).left (D.T.hom y) = y := by
      exact congrArg (fun p : D.T.left ⟶ D.T.left => p y) ht
    exact congrArg (D.i i).left he
  refine ⟨i,MorphismProperty.Over.Hom.ext ?_⟩
  have he := EtaLocSys.sectionThrough D.G.hom _ hw a.left hr
  rw [← Category.assoc,MorphismProperty.Over.w] at he
  exact (Category.id_comp _).symm.trans he

lemma pointsOrbit {X : Scheme.{u}} {L : Type u} [Field L]
    (f : Spec (.of L) ⟶ X) (Y : X.Etale) (r : M → (Y ⟶ Y)) (hr : SchemeTorsor Y r)
    (a : Spec (.of L) ⟶ Y.left) (ha : a ≫ Y.hom = f) :
    Function.Injective (fun i => a ≫ (r i).left) ∧
    ∀ b : Spec (.of L) ⟶ Y.left, b ≫ Y.hom = f → ∃ i, a ≫ (r i).left = b := by
  let T := Scheme.Etale.mk (𝟙 (Spec (.of L)))
  let Z := (change f).obj Y
  let s (b : Spec (.of L) ⟶ Y.left) (hb : b ≫ Y.hom = f) : T ⟶ Z :=
    MorphismProperty.Over.homMk (pullback.lift b (𝟙 _) (by rw [hb, Category.id_comp]))
      (pullback.lift_snd ..)
  obtain ⟨_,_,_,D,e,h,k⟩ := pullScheme f (EtaImages.pushCover f) Y r hr
  have hb : Function.Bijective (fun i => s a ha ≫ (change f).map (r i)) := by
    have hh := (orbit e h (s a ha)).bijective.comp (labels D)
    convert hh using 1
    exact funext fun i => (orbit_label D e h _ k (s a ha) i).symm
  have he (i : M) : (s a ha ≫ (change f).map (r i)).left ≫ pullback.fst _ _ =
      a ≫ (r i).left := by
    change ((s a ha).left ≫ ((change f).map (r i)).left) ≫ pullback.fst _ _ = _
    simp [s,change]
  constructor
  · intro i j hij
    apply hb.1
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · exact (he i).trans (hij.trans (he j).symm)
    · exact (MorphismProperty.Over.w (s a ha ≫ (change f).map (r i))).trans (MorphismProperty.Over.w (s a ha ≫ (change f).map (r j))).symm
  intro b h'
  obtain ⟨i,hi⟩ := hb.2 (s b h')
  refine ⟨i,?_⟩
  dsimp only at hi
  rw [← he,hi]
  exact pullback.lift_fst ..
end Points

section Translate
open GeoVolumeTwo.EtaTorsor
variable {K B L : Type u} [Field K] [CommRing B] [Algebra K B] [Field L] [Algebra K L]
  {m : ℕ} {Y : (Spec (.of K)).Etale}

def specHom {C : Type u} [CommRing C] [Algebra K C] (a : B →ₐ[K] C) :=
  Spec.map (CommRingCat.ofHom a.toRingHom)

lemma specHom_over {C : Type u} [CommRing C] [Algebra K C] (a : B →ₐ[K] C) :
    specHom a ≫ Spec.algebraMap K B = Spec.algebraMap K C := by
  unfold specHom Spec.algebraMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext a.commutes))

lemma specHom_inj {C : Type u} [CommRing C] [Algebra K C] {a b : B →ₐ[K] C}
    (h : specHom a = specHom b) : a = b :=
  AlgHom.ext fun x => ConcreteCategory.congr_hom (Spec.map_injective h) x

lemma actionOnRing (e : Spec (.of B) ≅ Y.left) (he : e.hom ≫ Y.hom = Spec.algebraMap K B)
    (g : Y ⟶ Y) : ∃ a : B →ₐ[K] B, specHom a ≫ e.hom = e.hom ≫ g.left := by
  obtain ⟨a,ha⟩ := Spec.map_surjective (e.hom ≫ g.left ≫ e.inv)
  have h : Spec.map a ≫ Spec.algebraMap K B = Spec.algebraMap K B := by
    rw [ha,← he,Category.assoc,Category.assoc,e.inv_hom_id_assoc,MorphismProperty.Over.w]
  unfold Spec.algebraMap at h
  rw [← Spec.map_comp] at h
  let f : B →ₐ[K] B := {a.hom with
    commutes' := fun x => ConcreteCategory.congr_hom (Spec.map_injective h) x}
  exact ⟨f,by change Spec.map a ≫ _ = _; rw [ha]; simp⟩

lemma actionTransfer (e : Spec (.of B) ≅ Y.left) (he : e.hom ≫ Y.hom = Spec.algebraMap K B)
    (r : Cyclic.{u} m → (Y ⟶ Y)) (hr : SchemeTorsor Y r) (a : B →ₐ[K] L) :
    ∃ (ρ : ZMod m → B →ₐ[K] B) (τ : B →ₐ[K] B),
      (∀ i, τ.comp (ρ (i+1)) = ρ i) ∧ Function.Bijective (fun i => a.comp (ρ i)) := by
  let c : ZMod m ≃ Cyclic.{u} m := (Multiplicative.ofAdd : ZMod m ≃ _).trans Equiv.ulift.symm
  choose ρ hρ using fun i => actionOnRing e he (r (c i))
  refine ⟨ρ,ρ (-1),fun i => ?_,?_⟩
  · apply specHom_inj
    apply (cancel_mono e.hom).mp
    have hc : c (-1) * c (i+1) = c i := by
      change c (-1 + (i+1)) = _
      rw [add_comm (-1),add_neg_cancel_right]
    change Spec.map (CommRingCat.ofHom ((ρ (-1)).toRingHom.comp (ρ (i+1)).toRingHom)) ≫ _ = _
    rw [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
    change specHom (ρ (-1)) ≫ specHom (ρ (i+1)) ≫ e.hom = _
    rw [hρ,← Category.assoc,hρ,Category.assoc,hρ]
    exact congrArg (fun g : Y ⟶ Y => e.hom ≫ g.left)
      ((hr.2.2.1.2 _ _).symm.trans (congrArg r hc))
  let b := specHom a ≫ e.hom
  have hb : b ≫ Y.hom = Spec.algebraMap K L := by
    unfold b
    rw [Category.assoc,he,specHom_over]
  obtain ⟨hi,hs⟩ := pointsOrbit (Spec.algebraMap K L) Y r hr b hb
  have hx (i : ZMod m) : specHom (a.comp (ρ i)) ≫ e.hom = b ≫ (r (c i)).left := by
    change Spec.map (CommRingCat.ofHom (a.toRingHom.comp (ρ i).toRingHom)) ≫ _ = _
    rw [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
    change specHom a ≫ specHom (ρ i) ≫ e.hom = _
    rw [hρ,← Category.assoc]
  constructor
  · intro i j h
    exact c.injective (hi ((hx i).symm.trans
      ((congrArg (fun g => specHom g ≫ e.hom) h).trans (hx j))))
  intro d
  obtain ⟨j,hj⟩ := hs (specHom d ≫ e.hom) (by rw [Category.assoc,he,specHom_over])
  obtain ⟨i,rfl⟩ := c.surjective j
  exact ⟨i,specHom_inj ((cancel_mono e.hom).mp ((hx i).trans hj))⟩
end Translate
theorem fieldKummer : FieldKummer.{u} := by
  intro K _ m hm _ ζ hζ Y r hr
  have : NeZero m := ⟨hm.ne'⟩
  have : IsFinite Y.hom := hr.1
  have : Surjective Y.hom := hr.2.1
  have : IsAffine Y.left := isAffine_of_isAffineHom (X := Y.left) (Y := Spec (.of K)) Y.hom
  let B := Γ(Y.left,⊤)
  let e : Spec B ≅ Y.left := Y.left.isoSpec.symm
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (e.hom ≫ Y.hom)
  let := φ.hom.toAlgebra
  have : Module.Finite K B := RingHom.finite_algebraMap.mp
    ((IsFinite.SpecMap_iff φ).mp (by rw [hφ];infer_instance))
  have : Algebra.Etale K B := RingHom.etale_algebraMap.mp
    (by have h : Etale (Spec.map φ) := by rw [hφ];infer_instance
        rw [HasRingHomProperty.Spec_iff (P := @Etale)] at h
        exact h)
  obtain ⟨y,_⟩ := Y.hom.surjective (⊥ : PrimeSpectrum K)
  have : Nontrivial B := PrimeSpectrum.nontrivial (R := B) (e.inv y)
  obtain ⟨p,hp⟩ := Ideal.exists_maximal B
  let L := AlgebraicClosure K
  let a := (IsAlgClosed.lift : (B ⧸ p) →ₐ[K] L).comp (Ideal.Quotient.mkₐ K p)
  obtain ⟨ρ,τ,hτ,ha⟩ := actionTransfer (B := B) e hφ.symm r hr a
  obtain ⟨z,hz,⟨d⟩⟩ := kummerAlgebra ζ hζ ρ τ hτ a ha
  have hi : IsIso (CommRingCat.ofHom d.symm.toAlgHom.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr d.symm.bijective
  refine ⟨z,hz,specHom d.symm.toAlgHom ≫ e.hom,by unfold specHom;infer_instance,?_⟩
  rw [Category.assoc,← hφ]
  exact specHom_over d.symm.toAlgHom

theorem extension : Specs.GeoVolumeTwo.EtaDvrCover.extension.{u} :=
  extensionOfFieldKummer fieldKummer

end GeoVolumeTwo.EtaDvrCover
