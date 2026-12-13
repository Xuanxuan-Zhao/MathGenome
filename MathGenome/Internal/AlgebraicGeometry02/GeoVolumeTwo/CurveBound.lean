import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FormalFunctions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierDivisorRestrictionSequences
import Mathlib.RingTheory.KrullDimension.Regular
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Puncture
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZMT
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SurfaceModels
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveBound
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SURA05
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PowerSeries
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped nonZeroDivisors
universe u
noncomputable section
namespace GeoVolumeTwo.CurveBound

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
variable (R : Type u) [CommRing R]

lemma component (p : Ideal R) [p.IsPrime] (hp : p ∈ minimalPrimes R)
    (K : Type u) [Field K] [Algebra (R ⧸ p) K] [IsFractionRing (R ⧸ p) K]
    [Module.Finite (R ⧸ p) (integralClosure (R ⧸ p) K)] :
    ∃ (M : ModuleCat.{u} R), Module.Finite R M ∧
    
    ∃ φ : integralClosure R (FractionRing R) →ₗ[R] M,
      ∀ x a (s : R⁰), x.val * algebraMap R (FractionRing R) s =
        algebraMap R (FractionRing R) a → φ x = 0 → a ∈ p := by
  letI := ((algebraMap (R ⧸ p) K).comp (algebraMap R (R ⧸ p))).toAlgebra
  haveI : IsScalarTower R (R ⧸ p) K := IsScalarTower.of_algebraMap_eq' rfl
  have hu (y : R⁰) : IsUnit (algebraMap R K y) := by
    rw [IsScalarTower.algebraMap_apply R (R ⧸ p) K]
    apply isUnit_iff_ne_zero.mpr
    intro h
    have h' := (IsFractionRing.injective (R ⧸ p) K) (h.trans (map_zero _).symm)
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
      (Ideal.Quotient.eq_zero_iff_mem.mp h') hp y.prop
  let g : FractionRing R →ₐ[R] K :=
    { IsLocalization.lift hu with commutes' := IsLocalization.lift_eq hu }
  let φ : integralClosure R (FractionRing R) →ₗ[R] integralClosure (R ⧸ p) K :=
    (g.toLinearMap.comp (integralClosure R (FractionRing R)).val.toLinearMap).codRestrict
      ((integralClosure (R ⧸ p) K).toSubmodule.restrictScalars R) (fun x =>
        (_root_.IsIntegral.map g (show _root_.IsIntegral R x.val from x.prop)).tower_top (A := R ⧸ p))
  refine ⟨ModuleCat.of R (integralClosure (R ⧸ p) K), ?_, φ, ?_⟩
  · exact Module.Finite.trans (R ⧸ p) (integralClosure (R ⧸ p) K)
  intro x a s hs hx
  have hz : g x.val = 0 := congrArg Subtype.val hx
  have h := congrArg g hs
  rw [map_mul,hz,zero_mul,AlgHom.commutes,IsScalarTower.algebraMap_apply R (R ⧸ p) K] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (IsFractionRing.injective (R ⧸ p) K (h.symm.trans (map_zero _).symm))

lemma finite_normalization [IsReduced R] [IsNoetherianRing R]
    (fin : ∀ (p : Ideal R) [p.IsPrime],
      Module.Finite (R ⧸ p) (integralClosure (R ⧸ p) (FractionRing (R ⧸ p)))) :
    Module.Finite R (integralClosure R (FractionRing R)) := by
  classical
  haveI : Finite (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  letI (p : minimalPrimes R) : p.val.IsPrime := p.prop.1.1
  haveI (p : minimalPrimes R) := fin p.val
  choose M hM φ hφ using fun p : minimalPrimes R =>
    component R p.val p.prop (FractionRing (R ⧸ p.val))
  letI := hM
  apply Module.Finite.of_injective (LinearMap.pi φ)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj R⁰ x.val
  change x.val * algebraMap R (FractionRing R) s = algebraMap R (FractionRing R) a at hs
  have ha : a ∈ sInf (minimalPrimes R) := by
    apply Ideal.mem_sInf.mpr
    intro q hq
    let p : minimalPrimes R := ⟨q,hq⟩
    exact hφ p x a s hs (congrFun hx p)
  rw [minimalPrimes, Ideal.sInf_minimalPrimes] at ha
  change a ∈ nilradical R at ha
  rw [nilradical_eq_zero] at ha
  rw [show a = 0 from ha, map_zero] at hs
  exact Subtype.ext ((IsLocalization.map_units (FractionRing R) s).mul_left_inj.mp
    (hs.trans (zero_mul _).symm))

lemma finite_length [IsNoetherianRing R] (hd : ringKrullDim R + 1 ≤ 2)
    [Module.Finite R (integralClosure R (FractionRing R))] :
    IsFiniteLength R (integralClosure R (FractionRing R) ⧸
      LinearMap.range (Algebra.linearMap R (integralClosure R (FractionRing R)))) := by
  let C := integralClosure R (FractionRing R)
  let N := LinearMap.range (Algebra.linearMap R C)
  let M := C ⧸ N
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := C)
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples R⁰ t
    (fun x : C => (x.val : FractionRing R))
  have hkill : Module.IsTorsionBy R M s.val := by
    apply (Module.isTorsionBy_quotient_iff N _).mpr
    intro x
    have hx : x ∈ Submodule.span R (↑t : Set C) := ht.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,ha⟩ := hs y hy
      exact ⟨a, Subtype.ext ha⟩
    | zero => simp
    | add x y _ _ h k => rw [smul_add]; exact N.add_mem h k
    | smul a x _ h => rw [smul_comm]; exact N.smul_mem a h
  let I := Ideal.span ({s.val} : Set R)
  have hdim := ringKrullDim_quotient_succ_le_of_nonZeroDivisor s.prop
  haveI : IsArtinianRing (R ⧸ I) := by
    rw [isArtinianRing_iff_krullDimLE_zero, Ring.krullDimLE_iff, Nat.cast_zero]
    have hh := (add_le_add_left hdim 1).trans hd
    change ringKrullDim (R ⧸ I) + 1 + 1 ≤ 2 at hh
    cases h : ringKrullDim (R ⧸ I) with
    | bot => exact bot_le
    | coe n =>
      rw [h, ← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_add,
        show (2 : WithBot ℕ∞) = ↑(2 : ℕ∞) by rfl, WithBot.coe_le_coe] at hh
      rw [← WithBot.coe_zero, WithBot.coe_le_coe]
      apply (ENat.add_le_add_iff_right (show (2 : ℕ∞) ≠ ⊤ by simp)).mp
      simpa [add_assoc, one_add_one_eq_two] using hh
  letI := hkill.module
  haveI : IsScalarTower R (R ⧸ I) M :=
    Module.IsTorsionBySet.isScalarTower ((Module.isTorsionBySet_span_singleton_iff _).mpr hkill)
  haveI : Module.Finite (R ⧸ I) M := Module.Finite.of_restrictScalars_finite R _ _
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I := I))⟩

theorem normalization : Specs.GeoVolumeTwo.CurveBound.normalization.{u} := by
  intro A _ _ _ _ _ _ hd hc c hn hu hr
  obtain ⟨_,F,_,_,_,_,_,hf,_⟩ := PowerSeries.finiteNormalization A 2
    (by simpa using hd) hc (ResidueField A) (RingEquiv.refl _)
  letI := F.toAlgebra
  haveI : Module.Finite (MvPowerSeries (Fin 2) (ResidueField A)) A := hf
  haveI : Module.Finite (D c) (B c) := by
    apply finite_normalization
    intro p hp
    haveI : IsLocalRing (D c ⧸ p) := IsLocalRing.of_surjective'
      ((Ideal.Quotient.mk p).comp (Ideal.Quotient.mk (Ideal.span {c})))
      (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
    exact (SURA05.seriesBase (ResidueField A)).1 (D c ⧸ p)
      (FractionRing (D c ⧸ p)) (FractionRing (D c ⧸ p))
  refine ⟨inferInstance, ?_⟩
  have h := finite_length (D c)
    ((ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hn)).trans hd.le)
  haveI := (isFiniteLength_iff_isNoetherian_isArtinian.mp h).2
  haveI : Module.Finite A (delta c) := Module.Finite.trans (D c) _
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, isArtinian_of_surjective_algebraMap
      (Ideal.Quotient.mk_surjective (I := Ideal.span {c}))⟩

open TopologicalSpace CategoryTheory.Limits
open private finiteClosed genericIso from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
open private map_genericPoint from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus

variable {W : Scheme.{u}}

open private lt_of_specializes_ne from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactorizationOfProperBirationalSurfaceMaps
lemma closed_below [IsIntegral W] (hd : schemeDimension W ≤ 2)
    {x y : W} (hx : x ≠ genericPoint W) (hy : x ⤳ y) (hne : y ≠ x) :
    IsClosed ({y} : Set W) := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  by_contra h
  have h₁ : x < genericPoint W := lt_of_specializes_ne (genericPoint_specializes x) hx
  have h₂ : y < x := lt_of_specializes_ne hy hne
  have h₃ : z < y := lt_of_specializes_ne (specializes_iff_mem_closure.mpr hz) h
  have hd' : Order.krullDim W ≤ 2 :=
    (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := W))).symm.le.trans hd
  have hb : Order.coheight z ≤ 2 :=
    WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim z).trans hd')
  have hlow : 3 ≤ Order.coheight z := by
    calc
      (3 : ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
      _ ≤ Order.coheight (genericPoint W) + 1 + 1 + 1 := by gcongr; exact zero_le
      _ ≤ Order.coheight x + 1 + 1 := by gcongr; exact Order.coheight_add_one_le h₁
      _ ≤ Order.coheight y + 1 := by gcongr; exact Order.coheight_add_one_le h₂
      _ ≤ Order.coheight z := Order.coheight_add_one_le h₃
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) (hlow.trans hb)

lemma finite_horizontal [IsIntegral W] [AlgebraicGeometry.IsNoetherian W]
    (hd : schemeDimension W ≤ 2) (F : Set W) (hf : IsClosed F)
    (hc : ∀ x : W, IsClosed ({x} : Set W) → x ∈ F)
    (S : Set W) (hs : Disjoint S F) (hg : genericPoint W ∉ closure S) :
    (closure S).Finite := by
  classical
  obtain ⟨T, ht, hcl, hir, he⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_closure (s := S))
  let U := {Z ∈ T | ¬ Z ⊆ F}
  have hu : U.Finite := ht.subset (fun _ h => h.1)
  have hsub : closure S ⊆ ⋃₀ U := by
    apply closure_minimal _ (hu.isClosed_sUnion fun Z hz => hcl Z hz.1)
    intro x hx
    obtain ⟨Z,hz,hxz⟩ := Set.mem_sUnion.mp (he ▸ (subset_closure hx) : x ∈ ⋃₀ T)
    exact Set.mem_sUnion_of_mem hxz ⟨hz, fun h => Set.disjoint_left.mp hs hx (h hxz)⟩
  refine Set.Finite.subset (hu.sUnion ?_) hsub
  intro Z hz
  obtain ⟨x,hx⟩ := QuasiSober.sober (hir Z hz.1) (hcl Z hz.1)
  have hxg : x ≠ genericPoint W := by
    intro e
    exact hg (he.symm ▸ Set.mem_sUnion_of_mem (e ▸ hx.mem) hz.1)
  have hxf : x ∉ F := fun h => hz.2 (hx.def ▸ closure_minimal (Set.singleton_subset_iff.mpr h) hf)
  have hfin : (Z ∩ F).Finite := finiteClosed ((hcl Z hz.1).inter hf)
    fun y hy => closed_below hd hxg (hx.specializes hy.1) (fun e => hxf (e ▸ hy.2))
  refine (hfin.insert x).subset ?_
  intro y hy
  by_cases e : y = x
  · exact Or.inl e
  · exact Or.inr ⟨hy,hc y (closed_below hd hxg (hx.specializes hy) e)⟩

variable {A : CommRingCat.{u}} [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]

lemma horizontal (f : W ⟶ Spec A) (hm : IsModification f)
    (hd : schemeDimension W ≤ 2) (c : A) (hn : c ≠ 0) :
    IsFinite ((punctured f c).ι.imageι ≫ proj f c) := by
  haveI : IsIntegral W := hm.2.1
  haveI : IsProper f := hm.2.2.1
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace f
  haveI : AlgebraicGeometry.IsNoetherian W := AlgebraicGeometry.IsNoetherian.mk
  haveI : IsClosedImmersion (inclusion c) := by
    apply IsClosedImmersion.spec_of_surjective
    exact Ideal.Quotient.mk_surjective
  let i : cut f c ⟶ W := pullback.fst f (inclusion c)
  haveI : IsClosedImmersion i := by unfold i; infer_instance
  haveI : IsLocallyNoetherian (cut f c) := LocallyOfFiniteType.isLocallyNoetherian i
  let j := (punctured f c).ι
  haveI : QuasiCompact j := by infer_instance
  have hi : i ≫ f = proj f c ≫ inclusion c := pullback.condition
  let S := i '' Set.range j
  have he : closure S = Set.range (j.imageι ≫ i) := by
    rw [show S = _ from (rfl : S = i '' Set.range j),
      i.isClosedMap.closure_image_eq_of_continuous i.continuous, ← j.support_ker,
      ← Scheme.IdealSheafData.range_subschemeι, ← Set.range_comp]
    rfl
  have hg : genericPoint W ∉ closure S := by
    obtain ⟨_, _⟩ := genericIso f hm.2.2.2
    rw [he]
    rintro ⟨x,hx⟩
    have eq : inclusion c (proj f c (j.imageι x)) = genericPoint (Spec A) := by
      change (proj f c ≫ inclusion c) (j.imageι x) = _
      rw [← hi, Scheme.Hom.comp_apply]
      change f ((j.imageι ≫ i) x) = _
      rw [hx,map_genericPoint f]
    rw [genericPoint_eq_bot_of_affine] at eq
    apply hn
    change c ∈ (⊥ : PrimeSpectrum A).asIdeal
    rw [← eq]
    change Ideal.Quotient.mk (Ideal.span {c}) c ∈ (proj f c (j.imageι x)).asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton c))]
    exact Ideal.zero_mem _
  have hfin : (closure S).Finite := by
    apply finite_horizontal hd (f ⁻¹' {closedPoint A})
      ((isClosed_singleton_closedPoint A).preimage f.continuous) _ S _ hg
    · intro x hx
      have h := f.isClosedMap _ hx
      rw [Set.image_singleton] at h
      exact (show f x = closedPoint A from
        Eq.symm (show closedPoint A ∈ ({f x} : Set (Spec A)) from
          h.closure_eq ▸ specializes_iff_mem_closure.mp (specializes_closedPoint (f x))))
    · rw [Set.disjoint_left]
      rintro _ ⟨_,⟨x,rfl⟩,rfl⟩ hx
      change (i ≫ f) (j x) = closedPoint A at hx
      rw [hi] at hx
      exact x.prop hx
  rw [he] at hfin
  haveI : LocallyQuasiFinite (j.imageι ≫ proj f c) := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro x
    exact Set.Finite.of_injOn (f := (j.imageι ≫ i)) (fun y _ => Set.mem_range_self y)
      (j.imageι ≫ i).injective.injOn hfin
  exact ZMT.properQuasiFiniteIsFinite (j.imageι ≫ proj f c)

lemma parameter [IsLocalRing R] [IsReduced R] [IsNoetherianRing R]
    (hd : ringKrullDim R + 1 = 2) :
    ∃ t : R, t ∈ R⁰ ∧ ∀ p : PrimeSpectrum R, t ∉ p.asIdeal ↔ p ≠ closedPoint R := by
  rw [← maximalIdeal_height_eq_ringKrullDim] at hd
  have hdim : (maximalIdeal R).height = 1 := by
    rw [← WithBot.coe_one, ← WithBot.coe_add, show (2 : WithBot ℕ∞) = ↑(2 : ℕ∞) by rfl,
      WithBot.coe_eq_coe] at hd
    exact le_antisymm ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hd.le)
      ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hd.ge)
  have hnot : ¬ (maximalIdeal R : Set R) ⊆ ⋃ p ∈ minimalPrimes R, (p : Set R) := by
    intro h
    obtain ⟨p,hp,hle⟩ := (Ideal.subset_union_prime_finite
      (minimalPrimes.finite_of_isNoetherianRing R) (f := id) ⊥ ⊥
      (fun i hi _ _ => hi.1.1)).mp h
    have he : maximalIdeal R = p := le_antisymm hle (le_maximalIdeal hp.1.1.ne_top)
    subst p
    rw [Ideal.height_eq_zero_iff.mpr hp] at hdim
    exact zero_ne_one hdim
  obtain ⟨t,ht,ht'⟩ := Set.not_subset.mp hnot
  have havo (p : Ideal R) (hp : p ∈ minimalPrimes R) : t ∉ p :=
    fun h => ht' (Set.mem_iUnion₂.mpr ⟨p,hp,h⟩)
  refine ⟨t, ?_, fun p => ⟨fun h e => h (e.symm ▸ ht), fun h => ?_⟩⟩
  · apply mem_nonZeroDivisors_iff_right.mpr
    intro a ha
    have h : a ∈ sInf (minimalPrimes R) :=
      Ideal.mem_sInf.mpr fun p hp =>
        (hp.1.1.mem_or_mem (ha.symm ▸ p.zero_mem)).resolve_right (havo p hp)
    rw [minimalPrimes, Ideal.sInf_minimalPrimes] at h
    change a ∈ nilradical R at h
    rw [nilradical_eq_zero] at h
    exact h
  · apply havo
    apply Ideal.height_eq_zero_iff.mp
    have hl : p.asIdeal < maximalIdeal R := lt_of_le_of_ne
      (le_maximalIdeal p.isPrime.ne_top) (fun e => h (PrimeSpectrum.ext e))
    have hb := Ideal.height_add_one_le_of_lt_of_isPrime hl
    rw [hdim] at hb
    exact nonpos_iff_eq_zero.mp ((ENat.add_le_add_iff_right
      (by simp : (1 : ℕ∞) ≠ ⊤)).mp (by simpa using hb))

lemma iso_over {X Y T : Scheme.{u}} (g : X ⟶ Y) (V : Y.Opens)
    [IsIso (g ∣_ V)] (k : T ⟶ Y) (h : Set.range k ⊆ V) :
    IsIso (pullback.snd g k) := by
  haveI : IsIso (pullback.snd g V.ι) := by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict]
    infer_instance
  have h' : Set.range k ⊆ Set.range V.ι := by rwa [V.range_ι]
  let l := IsOpenImmersion.lift V.ι k h'
  have : IsIso (pullback.snd g (l ≫ V.ι)) := by
    haveI : IsIso ((pullbackLeftPullbackSndIso g V.ι l).hom ≫ pullback.snd g (l ≫ V.ι)) := by
      rw [pullbackLeftPullbackSndIso_hom_snd]; infer_instance
    exact IsIso.of_isIso_comp_left (pullbackLeftPullbackSndIso g V.ι l).hom _
  rwa [show l ≫ V.ι = k from IsOpenImmersion.lift_fac _ _ _] at this

lemma open_model [IsIntegrallyClosed A] (hd : ringDimension A = 2)
    (f : W ⟶ Spec A) (hm : IsModification f) (c : A) (hn : c ≠ 0)
    (hu : ¬ IsUnit c) (hr : IsReduced (D c)) :
    ∃ (t : D c) (_ : t ∈ (D c)⁰)
      (l : Spec (.of (Localization.Away t)) ⟶ cut f c),
      IsOpenImmersion l ∧ Set.range l = (punctured f c : Set (cut f c)) ∧
      l ≫ proj f c = Spec.map (CommRingCat.ofHom (algebraMap (D c) (Localization.Away t))) := by
  haveI : Nontrivial (D c) :=
    Ideal.Quotient.nontrivial_iff.mpr (mt Ideal.span_singleton_eq_top.mp hu)
  haveI : IsLocalRing (D c) := IsLocalRing.of_surjective' (Ideal.Quotient.mk _)
    Ideal.Quotient.mk_surjective
  have hdim : ringKrullDim (D c) + 1 = 2 :=
    (ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hn) (mem_nonunits_iff.mpr hu)).trans hd
  obtain ⟨t,ht,h⟩ := parameter (D c) hdim
  let U : (Spec A).Opens := ⟨{closedPoint A}ᶜ, (isClosed_singleton_closedPoint A).isOpen_compl⟩
  let k := Spec.map (CommRingCat.ofHom (algebraMap (D c) (Localization.Away t)))
  haveI : IsOpenImmersion k := IsOpenImmersion.of_isLocalization t
  haveI : IsClosedImmersion (inclusion c) := by
    apply IsClosedImmersion.spec_of_surjective
    exact Ideal.Quotient.mk_surjective
  have hk : Set.range k = (inclusion c ⁻¹ᵁ U : Set (Spec (.of (D c)))) := by
    change Set.range (PrimeSpectrum.comap (algebraMap (D c) (Localization.Away t))) = _
    rw [PrimeSpectrum.localization_away_comap_range _ t]
    ext p
    change t ∉ p.asIdeal ↔ inclusion c p ≠ closedPoint A
    have he : inclusion c (closedPoint (D c)) = closedPoint A :=
      by
        have hh := (inclusion c).isClosedMap _ (isClosed_singleton_closedPoint (D c))
        rw [Set.image_singleton] at hh
        exact Eq.symm (show closedPoint A ∈ ({inclusion c (closedPoint (D c))} : Set (Spec A)) from
          hh.closure_eq ▸ specializes_iff_mem_closure.mp (specializes_closedPoint _))
    rw [h, ← he, (inclusion c).injective.ne_iff]
  haveI := ((ExceptionalSet.punctured A hd f hm).2 U (fun h => h rfl)).1
  haveI : IsIso (pullback.snd f (k ≫ inclusion c)) := by
    apply iso_over f U
    rintro _ ⟨x,rfl⟩
    exact (show k x ∈ (inclusion c ⁻¹ᵁ U : Set (Spec (.of (D c)))) by
      rw [← hk]; exact Set.mem_range_self _)
  haveI : IsIso (pullback.snd (proj f c) k) := by
    rw [show proj f c = pullback.snd f (inclusion c) from rfl,
      ← pullbackLeftPullbackSndIso_hom_snd]
    infer_instance
  let e := inv (pullback.snd (proj f c) k)
  refine ⟨t,ht,e ≫ pullback.fst (proj f c) k, inferInstance, ?_, ?_⟩
  · change Set.range ((pullback.fst (proj f c) k) ∘ e) = _
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ,
      IsOpenImmersion.range_pullbackFst]
    exact congrArg (fun s => (proj f c) ⁻¹' s) hk
  · rw [Category.assoc, pullback.condition, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

lemma restriction_to_fractions [IsIntegrallyClosed A] (hd : ringDimension A = 2)
    (f : W ⟶ Spec A) (hm : IsModification f) (c : A) (hn : c ≠ 0)
    (hu : ¬ IsUnit c) (hr : IsReduced (D c)) :
    ∃ g : Γ(cut f c, ⊤) →+* FractionRing (D c),
      (∀ a, g (constants f c a) = algebraMap (D c) (FractionRing (D c)) a) ∧
      ∀ x, g x = 0 ↔ (punctured f c).ι.appTop x = 0 := by
  obtain ⟨t,ht,l,hl,he,hp⟩ := open_model hd f hm c hn hu hr
  let T := CommRingCat.of (Localization.Away t)
  have ht' : IsUnit (algebraMap (D c) (FractionRing (D c)) t) :=
    IsLocalization.map_units _ (⟨t,ht⟩ : (D c)⁰)
  let b : T →+* FractionRing (D c) := IsLocalization.Away.lift t ht'
  have hb : Function.Injective b := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers t)]
    intro x y
    rw [Function.Injective.eq_iff (IsLocalization.injective T (Submonoid.powers_le.mpr ht)),
      show b _ = _ from IsLocalization.Away.lift_eq (S := T) t ht' x,
      show b _ = _ from IsLocalization.Away.lift_eq (S := T) t ht' y]
    exact (Function.Injective.eq_iff (IsLocalization.injective (FractionRing (D c))
      (le_refl (D c)⁰))).symm
  let r := l.appTop ≫ (Scheme.ΓSpecIso T).hom
  refine ⟨b.comp r.hom, ?_, ?_⟩
  · intro a
    have heq : (Scheme.ΓSpecIso (.of (D c))).inv ≫ (proj f c).appTop ≫ r =
        CommRingCat.ofHom (algebraMap (D c) T) := by
      unfold r
      rw [← Category.assoc (proj f c).appTop, ← Scheme.Hom.comp_appTop, hp,
        ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    change b (((Scheme.ΓSpecIso (.of (D c))).inv ≫ (proj f c).appTop ≫ r) a) = _
    rw [heq]
    exact IsLocalization.Away.lift_eq (S := T) t ht' a
  · intro x
    let j := (punctured f c).ι
    let e := IsOpenImmersion.isoOfRangeEq l j (he.trans (punctured f c).range_ι.symm)
    have eq : e.hom ≫ j = l := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    change b ((Scheme.ΓSpecIso T).hom (l.appTop x)) = 0 ↔ j.appTop x = 0
    rw [← eq, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    have hh := (ConcreteCategory.bijective_of_isIso (e.hom.appTop ≫ (Scheme.ΓSpecIso T).hom)).1
    exact map_eq_zero_iff (b.comp (e.hom.appTop ≫ (Scheme.ΓSpecIso T).hom).hom) (hb.comp hh)

omit [IsLocalRing A] [IsDomain A] [IsNoetherianRing A] in
lemma integral_constants (f : W ⟶ Spec A) (hm : IsModification f) (c : A) :
    (constants f c).IsIntegral := by
  haveI : IsProper f := hm.2.2.1
  haveI : IsProper (proj f c) := by unfold proj; infer_instance
  exact RingHom.IsIntegral.trans (Scheme.ΓSpecIso (.of (D c))).inv.hom (proj f c).appTop.hom
    (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (D c))).inv).2).to_isIntegral
    (isIntegral_appTop_of_universallyClosed _)

lemma quotient_embedding {S : Type u} [CommRing S] [Algebra R S]
    (hi : (algebraMap R S).IsIntegral) (g : S →ₐ[R] FractionRing R)
    (hg : Function.Injective g) :
    ∃ e : (S ⧸ LinearMap.range (Algebra.linearMap R S)) →ₗ[R]
      (integralClosure R (FractionRing R) ⧸ LinearMap.range
        (Algebra.linearMap R (integralClosure R (FractionRing R)))), Function.Injective e := by
  let N := LinearMap.range (Algebra.linearMap R S)
  let C := integralClosure R (FractionRing R)
  let P := LinearMap.range (Algebra.linearMap R C)
  let l := g.toLinearMap.codRestrict C.toSubmodule
    (fun x => (_root_.IsIntegral.map g (show _root_.IsIntegral R x from hi x)))
  have hl : N ≤ P.comap l := by
    rintro _ ⟨a,rfl⟩
    exact ⟨a, Subtype.ext (g.commutes a).symm⟩
  refine ⟨N.mapQ P l hl, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := N.mkQ_surjective y
  change Submodule.Quotient.mk (p := P) (l x) = 0 at hy
  obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero P).mp hy
  exact (Submodule.Quotient.mk_eq_zero N).mpr
    ⟨a,hg ((g.commutes a).trans (congrArg Subtype.val ha))⟩

open SchemeFoundations.DerivedSchemeSections (sections baseScalars cohomologyLongExact)
open Specs.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.ReesCohomologyFiniteness (baseMul baseSection)
open private thickening_ker_affine unitMap unitMap_app pushedUnit structureModule
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FormalFunctions
open private shortExact_of_basis from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierDivisorRestrictionSequences
open private cohomology_baseMul from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReesCohomologyFiniteness
open Puncture (O)

abbrev cutMap (f : W ⟶ Spec A) (c : A) : cut f c ⟶ W :=
  pullback.fst f (inclusion c)

omit [IsLocalRing A] [IsDomain A] [IsNoetherianRing A] in
lemma affine_kernel (f : W ⟶ Spec A) (c : A) {V : W.Opens} (hv : IsAffineOpen V) :
    RingHom.ker ((cutMap f c).app V).hom = Ideal.span {baseSection f V c} := by
  have h := thickening_ker_affine f (Ideal.span {c}) 1 hv
  let P (J : Ideal A) := RingHom.ker ((pullback.fst f
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))).app V).hom =
    J.map (baseSection f V).hom
  have he : P (Ideal.span {c}) := (pow_one (Ideal.span {c})) ▸ (show P (Ideal.span {c} ^ 1) from h)
  unfold P at he
  rw [Ideal.map_span,Set.image_singleton] at he
  exact he

lemma cut_sequence [IsIntegrallyClosed A] (hd : ringDimension A = 2)
    (f : W ⟶ Spec A) (hm : IsModification f) (c : A) (hn : c ≠ 0) :
    ∃ w : baseMul f (O W) c ≫ unitMap (cutMap f c) = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  haveI : IsIntegral W := hm.2.1
  haveI : IsClosedImmersion (cutMap f c) := by
    unfold cutMap inclusion
    infer_instance
  refine shortExact_of_basis _ _ W.isBasis_affineOpens ?_
  intro V hv
  refine ⟨?_,?_, (cutMap f c).app_surjective V hv⟩
  · by_cases h : Nonempty V
    · have h₀ : baseSection f V c ≠ 0 := by
        haveI := (ExceptionalSet.punctured A hd f hm).1
        have he : baseSection f V = (Scheme.ΓSpecIso A).inv ≫ f.appTop ≫
            W.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op := rfl
        rw [he]
        intro hz
        apply hn
        apply (ConcreteCategory.bijective_of_isIso
          ((Scheme.ΓSpecIso A).inv ≫ f.appTop)).1
        apply map_injective_of_isIntegral W (homOfLE (show V ≤ ⊤ from le_top))
        rw [map_zero,map_zero]
        exact hz
      change Function.Injective (fun y : Γ(W,V) => baseSection f V c * y)
      exact mul_right_injective₀ h₀
    · have : V = ⊥ := eq_bot_iff.mpr fun x hx => (h ⟨⟨x,hx⟩⟩).elim
      subst V
      exact fun x y _ => (Subsingleton.elim (α := Γ(W,⊥)) x y)
  · intro x
    change (cutMap f c).app V x = 0 ↔ ∃ y : Γ(W,V), baseSection f V c * y = x
    rw [← RingHom.mem_ker,affine_kernel f c hv,Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm

open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors
attribute [local instance] HasDerivedCategory.standard

lemma exact_function {T : Type u} [CommRing T] {M N P : ModuleCat.{u} T}
    {a : M ⟶ N} {b : N ⟶ P} (h : ExactPair a b) :
    Function.Exact a b := by
  intro x
  refine ⟨(ShortComplex.moduleCat_exact_iff _).mp h.exact x, ?_⟩
  rintro ⟨y,rfl⟩
  rw [← ConcreteCategory.comp_apply,h.zero]
  rfl

omit [IsLocalRing A] [IsDomain A] [IsNoetherianRing A] in
lemma connecting (f : W ⟶ Spec A) (c : A) {M : W.Modules} (q : O W ⟶ M)
    {w : baseMul f (O W) c ≫ q = 0} (h : (ShortComplex.mk _ _ w).ShortExact) :
    let F := sections (⊤ : W.Opens) ⋙ baseScalars f ⊤
    ∃ d : F.obj M ⟶ (baseCohomology f ⊤ 1).obj (O W),
      Function.Exact (F.map q) d ∧ ∀ x, c • x = 0 ↔ x ∈ Set.range d := by
  intro F
  obtain ⟨e,he⟩ := cohomologyLongExact.2.2 f ⊤
  let S := transportSystem (rightSystem (sections (⊤ : W.Opens) ⋙ baseScalars f ⊤)) (baseCohomologyValue f ⊤) e
  let δ : (baseCohomology f ⊤ 0).obj M ⟶ (baseCohomology f ⊤ 1).obj (O W) := S.δ h 0
  let b : F ≅ baseCohomology f ⊤ 0 :=
    CategoryTheory.Functor.isoWhiskerRight (sections (⊤ : W.Opens)).rightDerivedZeroIsoSelf.symm
      (baseScalars f ⊤)
  have h₁ : Function.Exact δ ((baseCohomology f ⊤ 1).map (baseMul f (O W) c)) :=
    exact_function (he.exact₁ h 0)
  have h₃ : Function.Exact ((baseCohomology f ⊤ 0).map q) δ :=
    exact_function (he.exact₃ h 0)
  refine ⟨b.hom.app M ≫ δ, ?_, ?_⟩
  · intro x
    rw [ConcreteCategory.comp_apply,h₃]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso (b.hom.app (O W))).2 y
      refine ⟨z, (ConcreteCategory.bijective_of_isIso (b.hom.app M)).1 ?_⟩
      rw [← ConcreteCategory.comp_apply,b.hom.naturality,ConcreteCategory.comp_apply,hy]
    · rintro ⟨y,rfl⟩
      refine ⟨b.hom.app _ y,?_⟩
      rw [← ConcreteCategory.comp_apply,← b.hom.naturality,ConcreteCategory.comp_apply]
  · intro x
    have hm : ((baseCohomology f ⊤ 1).map (baseMul f (O W) c)) x = c • x := by
      change ((baseScalars f ⊤).map ((cohomologyValue ⊤ 1).map (baseMul f (O W) c))) x = _
      rw [cohomology_baseMul]
      rfl
    rw [← hm, h₁]
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso (b.hom.app M)).2 y
      exact ⟨z,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨b.hom.app M y,rfl⟩

omit [IsLocalRing A] [IsDomain A] [IsNoetherianRing A] in
lemma base_comm (f : W ⟶ Spec A) (c : A) :
    baseSection f ⊤ ≫ (cutMap f c).appTop =
      CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {c})) ≫
        (Scheme.ΓSpecIso (.of (D c))).inv ≫ (proj f c).appTop := by
  have e : baseSection f ⊤ = (Scheme.ΓSpecIso A).inv ≫ f.appTop := by
    exact congrArg (fun t : Γ(Spec A, ⊤) ⟶ Γ(W,⊤) => (Scheme.ΓSpecIso A).inv ≫ t)
      (Scheme.Hom.appLE_eq_app (f := f) (U := ⊤))
  rw [e,Category.assoc,← Scheme.Hom.comp_appTop,
    show cutMap f c ≫ f = proj f c ≫ inclusion c from pullback.condition,
    Scheme.Hom.comp_appTop,← Category.assoc,← Category.assoc,
    Scheme.ΓSpecIso_inv_naturality]
  rfl

lemma base_surj [IsIntegrallyClosed A] (hd : ringDimension A = 2)
    (f : W ⟶ Spec A) (hm : IsModification f) : Function.Surjective (baseSection f ⊤) := by
  haveI := (ExceptionalSet.punctured A hd f hm).1
  have e : baseSection f ⊤ = (Scheme.ΓSpecIso A).inv ≫ f.appTop := by
    exact congrArg (fun t : Γ(Spec A, ⊤) ⟶ Γ(W,⊤) => (Scheme.ΓSpecIso A).inv ≫ t)
      (Scheme.Hom.appLE_eq_app (f := f) (U := ⊤))
  rw [e]
  exact (ConcreteCategory.bijective_of_isIso _).2

lemma torsion_iso {S H : Type u} [AddCommGroup S] [Module R S]
    [AddCommGroup H] [Module R H] (a : R) (d : S →ₗ[R] H) (N : Submodule R S)
    (h₁ : ∀ x, a • x = 0 ↔ x ∈ Set.range d)
    (h₂ : ∀ x, d x = 0 ↔ x ∈ N) :
    Nonempty (Submodule.torsionBy R H a ≃ₗ[R] S ⧸ N) := by
  let l := d.codRestrict (Submodule.torsionBy R H a) (fun x =>
    (Submodule.mem_torsionBy_iff _ _).mpr ((h₁ _).mpr ⟨x,rfl⟩))
  have hl : Function.Surjective l := by
    intro x
    obtain ⟨y,hy⟩ := (h₁ x.val).mp x.prop
    exact ⟨y,Subtype.ext hy⟩
  have eq : LinearMap.ker l = N := by
    ext x
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    exact h₂ x
  exact ⟨(l.quotKerEquivOfSurjective hl).symm.trans (Submodule.quotEquivOfEq _ _ eq)⟩

lemma constants_range [IsIntegrallyClosed A] (hd : ringDimension A = 2)
    (f : W ⟶ Spec A) (hm : IsModification f) (c : A) (x : Γ(cut f c,⊤)) :
    (∃ y : Γ(W,⊤), (cutMap f c).appTop y = x) ↔ ∃ a, constants f c a = x := by
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨a,rfl⟩ := base_surj hd f hm y
      exact ⟨Ideal.Quotient.mk _ a, congrArg (fun t : A ⟶ Γ(cut f c,⊤) => t a) (base_comm f c).symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨baseSection f ⊤ a, congrArg (fun t : A ⟶ Γ(cut f c,⊤) => t a) (base_comm f c)⟩

lemma identify [IsIntegrallyClosed A] (hd : ringDimension A = 2)
    (f : W ⟶ Spec A) (hm : IsModification f) (c : A) (hn : c ≠ 0) :
    letI := (constants f c).toAlgebra
    letI := ((constants f c).comp (algebraMap A (D c))).toAlgebra
    letI : IsScalarTower A (D c) Γ(cut f c, ⊤) := IsScalarTower.of_algebraMap_eq' rfl
    Nonempty (torsion f c ≃ₗ[A]
      (Γ(cut f c, ⊤) ⧸ LinearMap.range (Algebra.linearMap (D c) Γ(cut f c, ⊤)))) := by
  letI := (constants f c).toAlgebra
  letI := ((constants f c).comp (algebraMap A (D c))).toAlgebra
  letI : IsScalarTower A (D c) Γ(cut f c, ⊤) := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨w,h⟩ := cut_sequence hd f hm c hn
  obtain ⟨d,hd₀,hd₁⟩ := connecting f c (unitMap (cutMap f c)) h
  let F := sections (⊤ : W.Opens) ⋙ baseScalars f ⊤
  let M := pushedUnit (cutMap f c)
  let k : Γ(cut f c, ⊤) →ₗ[A] F.obj M :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        change constants f c (Ideal.Quotient.mk _ a) * x =
          (cutMap f c).appTop (baseSection f ⊤ a) * x
        exact congrArg (fun t : A ⟶ Γ(cut f c, ⊤) => t a * x) (base_comm f c).symm }
  let N := LinearMap.range (Algebra.linearMap (D c) Γ(cut f c, ⊤))
  refine torsion_iso A c (d.hom.comp k) (N.restrictScalars A) ?_ ?_
  · exact hd₁
  · intro x
    exact (hd₀ (k x)).trans (constants_range hd f hm c x)

open HomologicalComplex
open SchemeFoundations.DerivedSchemeSections (sectionsRestriction)

section
variable {T : Type u} [CommRing T] {K L : CochainComplex (ModuleCat.{u} T) ℕ}

lemma lift_boundary (φ : K ⟶ L) [Mono (homologyMap φ 1)]
    (x : K.X 1) (hx : K.d 1 2 x = 0)
    (y : L.X 0) (hy : L.d 0 1 y = φ.f 1 x) :
    ∃ z : K.X 0, K.d 0 1 z = x := by
  let S := ShortComplex.mk _ _ (K.iCycles_d 1 2)
  have hs : S.Exact := ShortComplex.exact_of_f_is_kernel S
    (K.cyclesIsKernel 1 2 ((ComplexShape.up ℕ).next_eq' (by decide)))
  obtain ⟨a,ha⟩ := (ShortComplex.moduleCat_exact_iff S).mp hs x hx
  change K.iCycles 1 a = x at ha
  have h : cyclesMap φ 1 a = L.toCycles 0 1 y := by
    apply (ModuleCat.mono_iff_injective (L.iCycles 1)).mp inferInstance
    rw [← ConcreteCategory.comp_apply,cyclesMap_i,ConcreteCategory.comp_apply,ha,
      ← ConcreteCategory.comp_apply,toCycles_i,hy]
  have hz : K.homologyπ 1 a = 0 := by
    apply (ModuleCat.mono_iff_injective (homologyMap φ 1)).mp inferInstance
    rw [← ConcreteCategory.comp_apply,homologyπ_naturality,ConcreteCategory.comp_apply,h,
      ← ConcreteCategory.comp_apply,toCycles_comp_homologyπ,map_zero]
    rfl
  let S' := ShortComplex.mk _ _ (K.toCycles_comp_homologyπ 0 1)
  have hs' : S'.Exact := ShortComplex.exact_of_g_is_cokernel S'
    (K.homologyIsCokernel 0 1 ((ComplexShape.up ℕ).prev_eq' (by decide)))
  obtain ⟨z,hz'⟩ := (ShortComplex.moduleCat_exact_iff S').mp hs' a hz
  change K.toCycles 0 1 z = a at hz'
  exact ⟨z, by rw [← toCycles_i,ConcreteCategory.comp_apply,hz',ha]⟩
end

lemma lift_on_resolution (V : W.Opens) (I : InjectiveResolution (O W))
    (hi : Function.Injective (((restrictionValue (show V ≤ ⊤ from le_top) 1).app (O W)).hom))
    (x : Γ(I.cocomplex.X 1, ⊤)) (hx : ((sections ⊤).map (I.cocomplex.d 1 2)) x = 0)
    (y : Γ(I.cocomplex.X 0, V)) (hy : ((sections V).map (I.cocomplex.d 0 1)) y =
        (I.cocomplex.X 1).val.map (homOfLE (show V ≤ ⊤ from le_top)).op x) :
    ∃ z : Γ(I.cocomplex.X 0, ⊤), ((sections ⊤).map (I.cocomplex.d 0 1)) z = x := by
  rw [← ModuleCat.mono_iff_injective] at hi
  unfold restrictionValue at hi
  rw [NatTrans.comp_app, InjectiveResolution.rightDerived_app_eq
    (sectionsRestriction (show V ≤ ⊤ from le_top)) I] at hi
  let φ := (NatTrans.mapHomologicalComplex (sectionsRestriction (show V ≤ ⊤ from le_top))
        (.up ℕ)).app I.cocomplex
  haveI : Mono (homologyMap φ 1) := by
    have hh := @mono_of_mono _ _ _ _ _ _ _ hi
    rw [mono_comp_iff_of_isIso] at hh
    exact @mono_of_mono _ _ _ _ _ _ _ hh
  exact lift_boundary φ x hx y hy

lemma map_one_restrict {M : W.Modules} (b : O W ⟶ M) (V : W.Opens) :
    M.val.map (homOfLE (show V ≤ ⊤ from le_top)).op ((sections ⊤).map b (1 : Γ(W,⊤))) =
    (sections V).map b (1 : Γ(W,V)) := by
  change M.val.map _ (b.val.app (Opposite.op ⊤) (1 : Γ(W,⊤))) = _
  rw [← PresheafOfModules.naturality_apply]
  exact congrArg (fun v : Γ(W,V) => (sections V).map b v)
    (map_one (W.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom)

lemma extend_splitting (V : W.Opens)
    (hi : Function.Injective (((restrictionValue (show V ≤ ⊤ from le_top) 1).app (O W)).hom)) :
    Puncture.SplittingExtends V := by
  rintro E p hp ⟨e⟩ ⟨s,hs⟩
  let I := injectiveResolution (O W)
  let i : O W ⟶ I.cocomplex.X 0 := I.ι.f 0
  let d := I.cocomplex.d 0 1
  let a := Injective.factorThru (e.hom ≫ i) (kernel.ι p)
  have ha : kernel.ι p ≫ a = e.hom ≫ i := Injective.comp_factorThru _ _
  have hi₀ : i ≫ d = 0 := I.ι_f_zero_comp_complex_d
  let S := ShortComplex.mk _ _ (kernel.condition p)
  have hS := ShortComplex.exact_kernel p
  have hz : kernel.ι p ≫ a ≫ d = 0 := by rw [← Category.assoc,ha,Category.assoc,hi₀,comp_zero]
  let b : O W ⟶ I.cocomplex.X 1 := hS.desc (a ≫ d) hz
  have hb : p ≫ b = a ≫ d := hS.g_desc _ _
  have hb' : b ≫ I.cocomplex.d 1 2 = 0 := by
    rw [← cancel_epi p,← Category.assoc,hb,Category.assoc,comp_zero]
    simp [d]
  let x := (sections ⊤).map b (1 : Γ(W,⊤))
  have hx : (sections ⊤).map (I.cocomplex.d 1 2) x = 0 := by
    unfold x
    rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,hb',
      CategoryTheory.Functor.map_zero]
    rfl
  have hy : (sections V).map d ((sections V).map a s) =
      (I.cocomplex.X 1).val.map (homOfLE (show V ≤ ⊤ from le_top)).op x := by
    rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,← hb,
      CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply,hs]
    exact (map_one_restrict b V).symm
  obtain ⟨z,hz'⟩ := lift_on_resolution V I hi x hx _ hy
  obtain ⟨t,ht⟩ := Puncture.global_hom z
  have ht' : t ≫ d = b := by
    apply (I.cocomplex.X 1).unitHomEquiv.injective
    apply PresheafOfModules.sections_ext
    intro U
    change (sections U.unop).map d ((sections U.unop).map t (1 : Γ(W,U.unop))) =
      (sections U.unop).map b (1 : Γ(W,U.unop))
    rw [ht]
    change d.val.app U ((I.cocomplex.X 0).val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op z) = _
    rw [PresheafOfModules.naturality_apply]
    change (I.cocomplex.X 1).val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op ((sections ⊤).map d z) = _
    rw [hz']
    exact map_one_restrict b U.unop
  have hr : (a - p ≫ t) ≫ d = 0 := by
    rw [Preadditive.sub_comp,Category.assoc,ht',hb,sub_self]
  let r : E ⟶ O W := I.exact₀.lift _ hr
  have hr' : r ≫ i = a - p ≫ t := I.exact₀.lift_f _ _
  have hre : kernel.ι p ≫ r = e.hom := by
    haveI : Mono i := inferInstanceAs (Mono (I.ι.f 0))
    rw [← cancel_mono i,Category.assoc,hr',Preadditive.comp_sub,ha,
      kernel.condition_assoc,zero_comp,sub_zero]
  let sp := ShortComplex.Splitting.ofExactOfRetraction S hS (r ≫ e.inv)
    (by change kernel.ι p ≫ _ = _; rw [← Category.assoc,hre,e.hom_inv_id]) hp
  have hv : sp.s ≫ p = 𝟙 _ := sp.s_g
  refine ⟨(sections ⊤).map sp.s (1 : Γ(W,⊤)), ?_⟩
  rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,hv,CategoryTheory.Functor.map_id]
  rfl

lemma lift_from_open {M : W.Modules} (q : O W ⟶ M) [Epi q]
    (he : kernel q ≅ O W) (V : W.Opens)
    (hi : Function.Injective (((restrictionValue (show V ≤ ⊤ from le_top) 1).app (O W)).hom))
    (x : Γ(M,⊤)) (hx : M.val.map (homOfLE (show V ≤ ⊤ from le_top)).op x = 0) :
    ∃ y : Γ(W,⊤), (sections ⊤).map q y = x := by
  obtain ⟨t,ht⟩ := Puncture.global_hom x
  obtain ⟨y,hy⟩ := Puncture.lift_of_extension V (extend_splitting V hi)
    q he t 0 (by rw [map_zero,ht,hx])
  refine ⟨y,hy.trans ((ht ⊤).trans ?_)⟩
  change M.val.map (𝟙 (Opposite.op (⊤ : W.Opens))) x = x
  change M.presheaf.map (𝟙 (Opposite.op (⊤ : W.Opens))) x = x
  rw [M.presheaf.map_id]; rfl

variable [IsIntegrallyClosed A] [IsAdicComplete (maximalIdeal A) A] [IsAlgClosed (ResidueField A)]

lemma lift_cut (hd : ringDimension A = 2) (hc : ringChar (ResidueField A) = ringChar A)
    (f : W ⟶ Spec A) (hm : IsNormalModification f) (c : A) (hn : c ≠ 0)
    (x : Γ(cut f c,⊤)) (hx : (punctured f c).ι.appTop x = 0) :
    ∃ a, constants f c a = x := by
  apply (constants_range hd f hm.1 c x).mp
  let U : (Spec A).Opens := ⟨{closedPoint A}ᶜ, (isClosed_singleton_closedPoint A).isOpen_compl⟩
  let V := f ⁻¹ᵁ U
  let q := unitMap (cutMap f c)
  obtain ⟨w,h⟩ := cut_sequence hd f hm.1 c hn
  haveI : Epi q := h.epi_g
  have e : kernel q ≅ O W :=
    IsLimit.conePointUniqueUpToIso (kernelIsKernel q) h.fIsKernel
  have he : punctured f c = cutMap f c ⁻¹ᵁ V := by
    unfold punctured
    rw [← show cutMap f c ≫ f = proj f c ≫ inclusion c from pullback.condition]
    rfl
  rw [he, Scheme.Opens.ι_appTop] at hx
  let P (Z : (cut f c).Opens) :=
    (cut f c).presheaf.map (homOfLE (show Z ≤ ⊤ from le_top)).op x = 0
  have hz : P (cutMap f c ⁻¹ᵁ V) := by
    have hh : (cutMap f c ⁻¹ᵁ V).ι ''ᵁ ⊤ = cutMap f c ⁻¹ᵁ V := by simp
    exact hh ▸ (show P ((cutMap f c ⁻¹ᵁ V).ι ''ᵁ ⊤) from hx)
  exact lift_from_open q e V (Puncture.injective A hd hc f hm) x hz

theorem model : Specs.GeoVolumeTwo.CurveBound.model.{u} := by
  intro A _ _ _ _ _ _ hd hc c hn hu hr W f hm
  let j := (punctured f c).ι
  letI := (constants f c).toAlgebra
  letI := ((constants f c).comp (algebraMap A (D c))).toAlgebra
  letI : IsScalarTower A (D c) Γ(cut f c, ⊤) := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsIntegral W := hm.1.2.1
  have hdim := ((SurfaceModels.complete A hd hc).2 W f hm.1).1
  obtain ⟨g,hg,hz⟩ := restriction_to_fractions hd f hm.1 c hn hu hr
  have hin : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := lift_cut hd hc f hm c hn x ((hz x).mp hx)
    rw [hg] at hx
    have ha := IsLocalization.injective (FractionRing (D c)) (le_refl (D c)⁰)
      (hx.trans (map_zero _).symm)
    rw [ha,map_zero]
  have hj : Function.Injective j.imageι.appTop.hom := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply hin
    rw [map_zero,hz]
    change j.appTop x = 0
    have he := congrArg (fun t => Scheme.Hom.appTop t) j.toImage_imageι
    rw [Scheme.Hom.comp_appTop] at he
    rw [← he,ConcreteCategory.comp_apply]
    exact (congrArg j.toImage.appTop.hom hx).trans (map_zero _)
  have hconst : Function.Injective (constants f c) := by
    intro a b hab
    apply IsLocalization.injective (FractionRing (D c)) (le_refl (D c)⁰)
    rw [← hg,← hg,hab]
  obtain ⟨e⟩ := identify hd f hm.1 c hn
  refine ⟨horizontal f hm.1 hdim c hn,hj,hconst,⟨e⟩,?_⟩
  let l : Γ(cut f c,⊤) →ₐ[D c] FractionRing (D c) := { g with commutes' := hg }
  obtain ⟨k,hk⟩ := quotient_embedding (D c) (integral_constants f hm.1 c) l hin
  exact ⟨(k.restrictScalars A).comp e.toLinearMap,hk.comp e.injective⟩

end GeoVolumeTwo.CurveBound
