import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA05
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFiniteField
import Mathlib.RingTheory.ZariskisMainTheorem
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

open AlgebraicGeometry CategoryTheory TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.ETAA05
set_option backward.isDefEq.respectTransparency false

variable {A K B : Type u} [CommRing A] [IsIntegrallyClosed A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing B] [Algebra A B] [Algebra.Etale A B]

/-- Algebraic ZMT supplies a local denominator. Normality puts both that denominator
and all the cleared numerators in the base ring. -/
lemma openSubalgebra (C : Subalgebra A K) [Algebra.FiniteType A C] [Algebra.QuasiFinite A C] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A C))) := by
  have inj : Function.Injective (algebraMap A C) :=
    fun _ _ h => IsFractionRing.injective A K (congrArg C.val h)
  have clear (p : PrimeSpectrum C) :
      ∃ a : A, algebraMap A C a ∉ p.asIdeal ∧
        ∀ x : C, ∃ n : ℕ, ∃ b : A, algebraMap A C a ^ n * x = algebraMap A C b := by
    have lift (x : C) (hx : _root_.IsIntegral A x) : ∃ a : A, algebraMap A C a = x := by
      obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.map C.val)
      exact ⟨a, Subtype.ext ha⟩
    obtain ⟨r, hr, hi, H⟩ := Algebra.zariskisMainProperty_iff.mp
      (Algebra.ZariskisMainProperty.of_finiteType (R := A) p.asIdeal)
    obtain ⟨a, rfl⟩ := lift r hi
    refine ⟨a, hr, fun x => ?_⟩
    obtain ⟨n, hn⟩ := H x
    obtain ⟨b, hb⟩ := lift _ hn
    exact ⟨n, b, hb.symm⟩
  have le (p q : PrimeSpectrum C)
      (h : PrimeSpectrum.comap (algebraMap A C) p = PrimeSpectrum.comap (algebraMap A C) q) :
      p.asIdeal ≤ q.asIdeal := by
    obtain ⟨a, ha, H⟩ := clear q
    intro x hx
    obtain ⟨n,b,hb⟩ := H x
    have hp : b ∈ (PrimeSpectrum.comap (algebraMap A C) p).asIdeal :=
      show algebraMap A C b ∈ p.asIdeal from hb ▸ p.asIdeal.mul_mem_left _ hx
    rw [h] at hp
    have hq : algebraMap A C b ∈ q.asIdeal := hp
    rw [← hb] at hq
    exact (q.isPrime.mem_or_mem hq).resolve_left (fun ht => ha (q.isPrime.mem_of_pow_mem _ ht))
  apply IsOpenImmersion.of_forall_source_exists
  · intro p q h
    exact PrimeSpectrum.ext (le_antisymm (le p q h) (le q p (Eq.symm h)))
  intro p
  obtain ⟨a, ha, H⟩ := clear p
  let r := algebraMap A C a
  let T := Localization.Away r
  have : IsLocalization.Away a T := by
    apply IsLocalization.Away.mk
    · rw [IsScalarTower.algebraMap_apply A C T]
      exact IsLocalization.Away.algebraMap_isUnit r
    · intro t
      obtain ⟨n,x,hx⟩ := IsLocalization.Away.surj r t
      obtain ⟨m,b,hb⟩ := H x
      refine ⟨n+m,b,?_⟩
      rw [IsScalarTower.algebraMap_apply A C T, IsScalarTower.algebraMap_apply A C T b,
        pow_add, ← mul_assoc, hx, ← hb, mul_comm (r ^ m), map_mul, map_pow]
    · intro x y h
      rw [IsScalarTower.algebraMap_apply A C T, IsScalarTower.algebraMap_apply A C T y] at h
      obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq r h
      exact ⟨n, inj (by simpa only [map_mul, map_pow] using hn)⟩
  refine ⟨_, Spec.map (CommRingCat.ofHom (algebraMap C T)), IsOpenImmersion.of_isLocalization r, ?_, ?_⟩
  · change p ∈ Set.range (PrimeSpectrum.comap (algebraMap C T))
    rw [PrimeSpectrum.localization_away_comap_range T r]
    exact ha
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq A C T]
    exact IsOpenImmersion.of_isLocalization a

/-- The image algebra gives a closed immersion. Since its composite with the étale
map is open, it is itself étale, hence an open immersion as well. -/
lemma sheet (f : B →ₐ[A] K) :
    ∃ U : (Spec (CommRingCat.of B)).Opens,
      (∀ x : PrimeSpectrum B, x ∈ U ↔ RingHom.ker f.toRingHom ≤ x.asIdeal) ∧
      IsOpenImmersion (U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  let j := Spec.map (CommRingCat.ofHom f.rangeRestrict.toRingHom)
  let g := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have : Algebra.FiniteType A f.range := .of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : Algebra.QuasiFinite A f.range :=
    .of_surjective_algHom f.rangeRestrict f.rangeRestrict_surjective
  have hj : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ f.rangeRestrict_surjective
  have hg : Etale g := (HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom (algebraMap A B))).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have h : IsOpenImmersion (j ≫ g) := by
    unfold j g
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show f.rangeRestrict.toRingHom.comp (algebraMap A B) = algebraMap A f.range from
        RingHom.ext f.rangeRestrict.commutes]
    exact openSubalgebra _
  have : Etale j := Etale.of_comp j g
  have : IsOpenImmersion j := IsOpenImmersion.of_flat_of_mono j
  refine ⟨j.opensRange, fun x => ?_, ?_⟩
  · change x ∈ Set.range (PrimeSpectrum.comap f.rangeRestrict.toRingHom) ↔ _
    rw [range_comap_of_surjective _ _ f.rangeRestrict_surjective, PrimeSpectrum.mem_zeroLocus]
    exact ⟨fun h b hb => h (show f.rangeRestrict b = 0 from Subtype.ext hb),
      fun h b hb => h (congrArg Subtype.val (show f.rangeRestrict b = 0 from hb))⟩
  · rw [← j.isoOpensRange_inv_comp, Category.assoc]
    change IsOpenImmersion (j.isoOpensRange.inv ≫ j ≫ g)
    infer_instance

/-- Flatness makes the generic projections jointly injective. A prime must then
contain one kernel, by taking the product of hypothetical counterexamples. -/
lemma generic (A K B : Type u) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [IsAlgClosed K] [CommRing B] [Algebra A B] [Algebra.Etale A B] :
    ∃ (I : Type u) (_ : Finite I) (f : I → B →ₐ[A] K),
      ∀ p : PrimeSpectrum B, ∃ i, RingHom.ker (f i).toRingHom ≤ p.asIdeal := by
  classical
  obtain ⟨I, hI, ⟨e⟩⟩ := EtaFiniteField.splitAlg K (K ⊗[A] B)
  let t : B →ₐ[A] K ⊗[A] B := Algebra.TensorProduct.includeRight
  let f (i : I) := (Pi.evalAlgHom A (fun _ : I => K) i).comp
    ((e.toAlgHom.restrictScalars A).comp t)
  refine ⟨I, hI, f, fun p => ?_⟩
  let := Fintype.ofFinite I
  by_contra! h
  choose b hb hn using fun i => Set.not_subset.mp
    (show ¬ (RingHom.ker (f i).toRingHom : Set B) ⊆ p.asIdeal from h i)
  have hz : ∏ i, b i = 0 := by
    apply (show Function.Injective t from
      Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective A K))
    apply e.injective
    funext i
    change f i (∏ j, b j) = f i 0
    rw [map_prod, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (show f i (b i) = 0 from hb i)
  obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp
    (show ∏ i, b i ∈ p.asIdeal by rw [hz]; exact p.asIdeal.zero_mem)
  exact hn i hi

theorem decomposition : Specs.GeoVolumeTwo.ETAA05.decomposition.{u} := by
  intro A K _ _ _ _ _ _ _ X _ _
  let B := Γ(X.left, ⊤)
  let e := X.left.isoSpec
  let g := Spec.preimage (e.inv ≫ X.hom)
  let := g.hom.toAlgebra
  have hg : Spec.map (CommRingCat.ofHom (algebraMap A B)) = e.inv ≫ X.hom :=
    Spec.map_preimage _
  have : Algebra.Etale A B := by
    apply RingHom.etale_algebraMap.mp
    apply (HasRingHomProperty.Spec_iff (P := @Etale)
      (φ := CommRingCat.ofHom (algebraMap A B))).mp
    rw [hg]
    infer_instance
  obtain ⟨I, hI, f, cover⟩ := generic A K B
  let ker (i : I) := RingHom.ker (f i).toRingHom
  let J := Set.range ker
  have pieces (q : J) : ∃ U : (Spec B).Opens,
      (∀ x : PrimeSpectrum B, x ∈ U ↔ q.val ≤ x.asIdeal) ∧
      IsOpenImmersion (U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
    obtain ⟨q, i, rfl⟩ := q
    exact sheet (f i)
  choose U mem hU using pieces
  -- An open containing a common specialization contains both generic points.
  have overlap (p q : J) (x : PrimeSpectrum B) (hp : x ∈ U p) (hq : x ∈ U q) :
      q.val ≤ p.val := by
    have prime : p.val.IsPrime := by
      obtain ⟨p,i,rfl⟩ := p
      exact RingHom.ker_isPrime _
    let y : PrimeSpectrum B := ⟨p.val, prime⟩
    have hs : y ⤳ x := (PrimeSpectrum.le_iff_specializes y x).mp ((mem p x).mp hp)
    exact (mem q y).mp (hs.mem_open (U q).isOpen hq)
  refine ⟨J, Set.finite_range ker |>.to_subtype, fun q => e.hom ⁻¹ᵁ U q, ?_, ?_, ?_⟩
  · apply top_unique
    intro x _
    obtain ⟨i,hi⟩ := cover (e.hom x)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨ker i,i,rfl⟩, (mem _ _).mpr hi⟩
  · intro p q hne
    rw [disjoint_iff_inf_le]
    intro x hx
    exact False.elim (hne (Subtype.ext (le_antisymm
      (overlap q p (e.hom x) hx.2 hx.1) (overlap p q (e.hom x) hx.1 hx.2))))
  · intro q
    let j := e.hom.resLE (U q) _ le_rfl
    have hj : IsOpenImmersion j := by
      have : IsOpenImmersion (j ≫ (U q).ι) := by
        unfold j
        rw [Scheme.Hom.resLE_comp_ι]
        infer_instance
      exact IsOpenImmersion.of_comp _ (U q).ι
    have heq : j ≫ (U q).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) =
        (e.hom ⁻¹ᵁ U q).ι ≫ X.hom := by
      unfold j
      rw [hg, Scheme.Hom.resLE_comp_ι_assoc, e.hom_inv_id_assoc]
    rw [← heq]
    exact inferInstance
end GeoVolumeTwo.ETAA05
