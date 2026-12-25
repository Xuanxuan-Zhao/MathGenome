import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Socle
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Regular.Flat
import Mathlib.LinearAlgebra.Dual.Lemmas
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Gorenstein.RegularAndCompleteIntersection
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Gorenstein.TypeOneCriterion

noncomputable section

open MvPolynomial CategoryTheory CategoryTheory.Abelian

namespace JointGeometry.GEO02_D03_A02_Socle

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem ker_constantCoeff_eq_idealOfVars (K : Type u) [Field K] (σ : Type v) :
    RingHom.ker (MvPolynomial.constantCoeff (R := K) (σ := σ)) = idealOfVars σ K := by
  ext p
  rw [← pow_one (idealOfVars σ K), mem_pow_idealOfVars_iff', RingHom.mem_ker]
  change p.coeff 0 = 0 ↔ ∀ x : σ →₀ ℕ, x.degree < 1 → p.coeff x = 0
  constructor
  · intro h x hx
    rwa [(Finsupp.degree_eq_zero_iff x).mp (Nat.lt_one_iff.mp hx)]
  · intro h
    exact h 0 (by simp)

private theorem variable_nilpotent_mod {K : Type u} [Field K] {σ : Type v}
    (I : Ideal (MvPolynomial σ K)) (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    [IsArtinianRing (MvPolynomial σ K ⧸ I)] (i : σ) :
    IsNilpotent (Ideal.Quotient.mk I (X i)) := by
  let q := Ideal.Quotient.mk I
  obtain ⟨n, a, ha⟩ := IsArtinian.exists_pow_succ_smul_dvd (q (X i)) (1 : MvPolynomial σ K ⧸ I)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [smul_eq_mul, mul_one, ← map_pow] at ha
  change q (X i ^ (n + 1)) * q p = q (X i ^ n) at ha
  rw [← map_mul] at ha
  have hd : (X i ^ (n + 1) : MvPolynomial σ K).IsHomogeneous (n + 1) := by
    simpa using (isHomogeneous_X K i).pow (n + 1)
  have hz : homogeneousComponent n (X i ^ (n + 1) * p) = 0 := by
    have h := DirectSum.coe_decompose_mul_of_left_mem_of_not_le
      (homogeneousSubmodule σ K) (b := p) (n := n) hd (by omega)
    change (MvPolynomial.decomposition.decompose' (X i ^ (n + 1) * p) n :
      MvPolynomial σ K) = 0 at h
    rwa [MvPolynomial.decomposition.decompose'_apply] at h
  have hm := homogeneousComponent_mem_of_mem hI
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp ha) n
  have hd' : (X i ^ n : MvPolynomial σ K).IsHomogeneous n := by
    simpa using (isHomogeneous_X K i).pow n
  rw [map_sub, hz, homogeneousComponent_eq_self hd', zero_sub, neg_mem_iff] at hm
  exact ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm⟩

/-- The quotient of the localization at the homogeneous maximal ideal agrees
with the original quotient whenever all its denominators are already units. -/
private theorem localized_quotient_equiv {S : Type*} [CommRing S]
    (I m : Ideal S) [m.IsPrime]
    (hu : ∀ a : m.primeCompl, IsUnit (Ideal.Quotient.mk I (a : S))) :
    Nonempty ((Localization.AtPrime m ⧸ I.map (algebraMap S (Localization.AtPrime m)))
      ≃+* S ⧸ I) := by
  let L := Localization.AtPrime m
  let q := Ideal.Quotient.mk I
  let g : L →+* S ⧸ I := IsLocalization.lift hu
  have hg : ∀ x : S, g (algebraMap S L x) = q x := IsLocalization.lift_eq hu
  have hsurj : Function.Surjective g := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨algebraMap S L x, hg x⟩
  have hk : I.map (algebraMap S L) = RingHom.ker g := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change g (algebraMap S L x) = 0
      rw [hg]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    · intro a ha
      obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj m.primeCompl a
      have hx : x ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [← hg, ← hxy, map_mul, RingHom.mem_ker.mp ha, zero_mul]
      have hmem : a * algebraMap S L (y : S) ∈ I.map (algebraMap S L) :=
        hxy.symm ▸ Ideal.mem_map_of_mem (algebraMap S L) hx
      obtain ⟨z, hz⟩ := (IsLocalization.map_units L y).exists_right_inv
      have h := Ideal.mul_mem_right z _ hmem
      rwa [mul_assoc, hz, mul_one] at h
  exact ⟨(Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

private theorem socle_finrank_of_gorenstein (A : Type*) [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] (hg : AdvCommAlg.Gorenstein.LocalGorenstein A) :
    Module.finrank (IsLocalRing.ResidueField A) (AdvCommAlg.Gorenstein.socle A A) = 1 := by
  open AdvCommAlg in
  have h := (Gorenstein.localGorenstein_iff_cohenMacaulay_type_one A).mp hg
  have hdim : ringKrullDim A = 0 :=
    le_antisymm (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 0 A))
      ringKrullDim_nonneg_of_nontrivial
  have hd := (CohenMacaulay.localCohenMacaulay_self_iff A).mp h.1
  rw [← Depth.depth_eq_libraryDepth (ModuleCat.of A A),
    ← (Depth.depth_finite A (ModuleCat.of A A)).2, hdim] at hd
  have hz : Depth.depthDegree A (ModuleCat.of A A) = 0 := by exact_mod_cast hd
  have ht := h.2
  unfold Gorenstein.ringType Depth.moduleType at ht
  rw [hz] at ht
  obtain ⟨s, _⟩ := Gorenstein.hom_socle_equiv A A
  let e : Depth.ResidueExt (ModuleCat.of A A) 0 ≃ₗ[A] Gorenstein.socle A A :=
    Ext.linearEquiv₀.trans (ModuleCat.homLinearEquiv.trans (s.restrictScalars A))
  exact (Depth.residueLinearEquiv A e).finrank_eq.symm.trans ht


theorem artinianCompleteIntersectionSocle :
    Specs.artinianCompleteIntersectionSocleType.{u, v} := by
  classical
  intro K _ σ _ forms hforms hregular I A hArt q m
  let S := MvPolynomial σ K
  let ev : S →+* K := MvPolynomial.constantCoeff
  let M : Ideal S := RingHom.ker ev
  have hev : Function.Surjective ev := fun c => ⟨C c, constantCoeff_C σ c⟩
  have hM : M.IsMaximal := RingHom.ker_isMaximal_of_surjective ev hev
  let _ : M.IsPrime := hM.isPrime
  have hformM : ∀ f ∈ forms, f ∈ M := by
    intro f hf
    obtain ⟨d, hd, hfd⟩ := hforms f hf
    change f.coeff 0 = 0
    by_contra hn
    have hd0 := hfd (d := 0) hn
    simp at hd0
    omega
  have hIM : I ≤ M := Ideal.span_le.mpr hformM
  have hI : I.IsHomogeneous (homogeneousSubmodule σ K) := by
    apply Ideal.homogeneous_span
    intro f hf
    obtain ⟨d, _, hfd⟩ := hforms f hf
    exact ⟨d, hfd⟩
  let ε : A →+* K := Ideal.Quotient.lift I ev fun f hf => hIM hf
  have hε : Function.Surjective ε := fun c => ⟨q (C c), constantCoeff_C σ c⟩
  have hmker : m = RingHom.ker ε := by
    change M.map q = _
    have hcomap : Ideal.comap q (RingHom.ker ε) = M := rfl
    rw [← hcomap, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]
  have hm : m.IsMaximal := hmker ▸ RingHom.ker_isMaximal_of_surjective ε hε
  have hmspan : m = Ideal.span (Set.range fun i : σ => q (X i)) := by
    change M.map q = _
    rw [show M = idealOfVars σ K from ker_constantCoeff_eq_idealOfVars K σ,
      idealOfVars, Ideal.map_span, ← Set.range_comp]
    rfl
  let _ : IsLocalRing A := IsLocalRing.of_unique_max_ideal ⟨m, hm, fun J hJ => by
    have : J.IsPrime := hJ.isPrime
    symm
    apply hm.eq_of_le hJ.ne_top
    rw [hmspan, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := variable_nilpotent_mod I hI i
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance n (hn ▸ J.zero_mem)⟩
  have hmm : m = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal hm
  let L := Localization.AtPrime M
  let g : S →+* L := algebraMap S L
  let ys := forms.map g
  have hym : ∀ b ∈ ys, b ∈ IsLocalRing.maximalIdeal L := by
    intro b hb
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L M f).mpr (hformM f hf)
  have hyr : RingTheory.Sequence.IsRegular L ys :=
    hregular.toIsWeaklyRegular.isRegular_of_isLocalization_of_mem L M hformM
  have hu : ∀ a : M.primeCompl, IsUnit (q (a : S)) := by
    intro a
    by_contra hn
    have ha : q (a : S) ∈ m := hmm.symm ▸
      (IsLocalRing.mem_maximalIdeal (q (a : S))).mpr hn
    exact a.property (show ev a = 0 from by
      have h := hmker ▸ ha
      exact h)
  obtain ⟨e⟩ := localized_quotient_equiv I M hu
  have hys : Ideal.ofList ys = I.map g := (Ideal.map_ofList g forms).symm
  let e' := (Ideal.quotEquivOfEq hys).trans e
  let _ := AdvCommAlg.Gorenstein.sequenceQuotientLocalRing L ys hym
  have hgor : AdvCommAlg.Gorenstein.LocalGorenstein A :=
    (AdvCommAlg.Gorenstein.localGorenstein_ringEquiv e').mp
      (AdvCommAlg.Gorenstein.completeIntersection_gorenstein L ys hym hyr)
  let F := IsLocalRing.ResidueField A
  let N := AdvCommAlg.Gorenstein.socle A A
  have hF : Module.finrank K F = 1 := by
    apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    refine ⟨(algebraMap K F).injective, ?_⟩
    intro x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := A) x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨ev p, ?_⟩
    change IsLocalRing.residue A (q (C (ev p))) = IsLocalRing.residue A (q p)
    apply sub_eq_zero.mp
    rw [← map_sub, IsLocalRing.residue_eq_zero_iff, ← hmm, hmker, RingHom.mem_ker, map_sub]
    change ev (C (ev p)) - ev p = 0
    rw [show ev (C (ev p)) = ev p from constantCoeff_C σ (ev p), sub_self]
  let W := m.annihilator
  have hWN : W = N := by
    ext a
    rw [Submodule.mem_annihilator, AdvCommAlg.Gorenstein.mem_socle_iff, ← hmm]
    exact ⟨fun h b hb => by simpa only [smul_eq_mul, mul_comm b a] using h b hb,
      fun h b hb => by simpa only [smul_eq_mul, mul_comm b a] using h b hb⟩
  let U := W.restrictScalars K
  have : IsScalarTower K A F :=
    IsScalarTower.of_algebraMap_eq' (R := K) (S := A) (A := F) rfl
  have : IsScalarTower K F N := IsScalarTower.to₁₃₄ K A F N
  have hU : Module.finrank K U = 1 := by
    change Module.finrank K (W.restrictScalars K) = 1
    rw [hWN]
    change Module.finrank K N = 1
    rw [← Module.finrank_mul_finrank K F N, hF, socle_finrank_of_gorenstein A hgor, one_mul]
  refine ⟨hU, ?_⟩
  obtain ⟨s, hs, hspan⟩ := finrank_eq_one_iff'.mp hU
  have hsA : (s : A) ≠ 0 := fun h => hs (Subtype.ext h)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (s : A)
  obtain ⟨d, hd⟩ : ∃ d, q (homogeneousComponent d p) ≠ 0 := by
    by_contra! h
    apply hsA
    rw [← hp, ← sum_homogeneousComponent (φ := p), map_sum]
    exact Finset.sum_eq_zero fun j _ => h j
  -- Choose a dual vector on the quotient and project polynomials to degree d.
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero K hd
  let f₀ : S →ₗ[K] K :=
    ℓ.comp ((Ideal.Quotient.mkₐ K I).toLinearMap.comp (homogeneousComponent d))
  have hf₀ : I.restrictScalars K ≤ LinearMap.ker f₀ := by
    intro a ha
    change ℓ (q (homogeneousComponent d a)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_of_mem hI ha d), map_zero]
  let φ : A →ₗ[K] K := (I.restrictScalars K).liftQ f₀ hf₀
  have hφ (a : S) : φ (q a) = ℓ (q (homogeneousComponent d a)) := rfl
  have hφs : φ (s : A) ≠ 0 := by rwa [← hp, hφ]
  refine ⟨d, φ, fun a => ?_, ?_⟩
  · simp only [hφ, homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous d a)]
  · intro J hJ
    have hmeet := AdvCommAlg.Gorenstein.socle_isEssential A J hJ
    rw [Submodule.range_subtype] at hmeet
    change J ⊓ N ≠ ⊥ at hmeet
    rw [← hWN] at hmeet
    obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hmeet
    let t : U := ⟨a, ha.2⟩
    obtain ⟨c, hc⟩ := hspan t
    have hcA : c • (s : A) = a := congrArg Subtype.val hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact ha0 (by simpa using hcA.symm)
    exact ⟨a, ha.1, by rw [← hcA, map_smul, smul_eq_mul]; exact mul_ne_zero hc0 hφs⟩

end JointGeometry.GEO02_D03_A02_Socle
