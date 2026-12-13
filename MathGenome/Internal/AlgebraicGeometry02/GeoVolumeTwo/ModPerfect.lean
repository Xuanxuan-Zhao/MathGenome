import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModPerfect
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CohBase
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits SchemeFoundations.PerfectComplex
open Module Filter
open scoped Topology
universe u
noncomputable section
namespace GeoVolumeTwo.ModPerfect
open private SchemeFoundations.PerfectComplex.fiber_dim_formula
  SchemeFoundations.PerfectComplex.fiber_finrank_eventually_le
  SchemeFoundations.PerfectComplex.finite_cokernel
  SchemeFoundations.PerfectComplex.boundedFiniteProjective_baseChange
  SchemeFoundations.PerfectComplex.finrank_extend_algebraMap
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PerfectComplexFiberDimensions

variable {A : Type u} [CommRing A]

attribute [local instance] Module.finitePresentation_of_projective
theorem upper : Specs.GeoVolumeTwo.ModPerfect.upper.{u} := by
  intro A _ K hK i p r hr
  let S := K.sc i
  have h₂ : Module.Finite A S.X₂ := (hK.2 i).1
  have h₃ : Module.Finite A S.X₃ := (hK.2 ((ComplexShape.up ℤ).next i)).1
  have : Module.Projective A S.X₃ := (hK.2 ((ComplexShape.up ℤ).next i)).2
  have : Module.Finite A ↑(cokernel S.f : ModuleCat.{u} A) := SchemeFoundations.PerfectComplex.finite_cokernel S.f
  have : Module.Finite A ↑(cokernel S.g : ModuleCat.{u} A) := SchemeFoundations.PerfectComplex.finite_cokernel S.g
  filter_upwards [SchemeFoundations.PerfectComplex.fiber_finrank_eventually_le (cokernel S.f) p,
    SchemeFoundations.PerfectComplex.fiber_finrank_eventually_le (cokernel S.g) p,
    (Module.isLocallyConstant_rankAtStalk (R := A) (M := S.X₃)).eventually_eq p] with q hf hg he
  have hp := SchemeFoundations.PerfectComplex.fiber_dim_formula K hK i p
  have hq := SchemeFoundations.PerfectComplex.fiber_dim_formula K hK i q
  dsimp only at hp hq
  unfold S at hf hg he
  omega

private def sign (i : ℤ) : ℤ := (-1 : ℤ)^i.natAbs
private lemma sign_next (i : ℤ) : sign (i+1) = -sign i := by
  unfold sign
  by_cases hi : 0 ≤ i
  · rw [show (i+1).natAbs = i.natAbs + 1 by omega, pow_succ, mul_neg_one]
  · rw [show i.natAbs = (i+1).natAbs + 1 by omega, pow_succ, mul_neg_one, neg_neg]

private lemma shiftSum (f : ℤ → ℤ) :
    (∑ᶠ i, sign i * f (i+1)) = -(∑ᶠ i, sign i * f i) := by
  rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun i => sign i * f i),
    ← finsum_neg_distrib]
  apply finsum_congr
  intro i
  simp [sign_next]

private lemma dim_out (K : Cochain A) (i : ℤ) (hi : IsZero (K.X i)) (p : PrimeSpectrum A) :
    fiberDimension K i p = 0 := by
  let L := SchemeFoundations.PerfectComplex.baseChange (algebraMap A p.asIdeal.ResidueField) K
  have h : IsZero (L.X i) := (extend (algebraMap A p.asIdeal.ResidueField)).map_isZero hi
  have : Subsingleton (L.homology i) := ModuleCat.isZero_iff_subsingleton.mp
    ((h.of_mono (L.iCycles i)).of_epi (L.homologyπ i))
  exact finrank_zero_of_subsingleton

private lemma euler_eq (K : Cochain A) (hK : BoundedFiniteProjective K) (p : PrimeSpectrum A) :
    (∑ᶠ i, sign i * (fiberDimension K i p : ℤ)) =
      ∑ᶠ i, sign i * (rankAtStalk (K.X i) p : ℤ) := by
  let C (i : ℤ) : ℤ := finrank p.asIdeal.ResidueField
    (p.asIdeal.Fiber ↑(cokernel (K.d (i-1) i) : ModuleCat.{u} A))
  let R (i : ℤ) : ℤ := rankAtStalk (K.X i) p
  let H (i : ℤ) : ℤ := fiberDimension K i p
  have eq (i : ℤ) : H i + R (i+1) = C i + C (i+1) := by
    have h := SchemeFoundations.PerfectComplex.fiber_dim_formula K hK i p
    have h₁ : fiberDimension K i p + rankAtStalk (K.X ((ComplexShape.up ℤ).next i)) p =
      finrank p.asIdeal.ResidueField (p.asIdeal.Fiber ↑(cokernel (K.d ((ComplexShape.up ℤ).prev i) i) : ModuleCat.{u} A)) +
      finrank p.asIdeal.ResidueField (p.asIdeal.Fiber ↑(cokernel (K.d i ((ComplexShape.up ℤ).next i)) : ModuleCat.{u} A)) := h
    rw [ComplexShape.next_eq' _ (show i + 1 = i+1 from rfl),
      ComplexShape.prev_eq' _ (show i-1+1 = i by omega)] at h₁
    unfold H R C
    rw [add_sub_cancel_right]
    exact_mod_cast h₁
  obtain ⟨a,b,hb⟩ := hK.1
  have fin (f : ℤ → ℤ) (hf : ∀ i, IsZero (K.X i) → f i = 0) (n : ℤ) :
      Function.HasFiniteSupport (fun i => sign i * f (i+n)) := by
    apply (Set.finite_Icc (a-n) (b-n)).subset
    intro i hi
    by_contra he
    simp only [Set.mem_Icc] at he
    exact hi (by dsimp; rw [hf _ (hb _ (by omega)),mul_zero])
  have hf := fin H (fun i h => by simp [H,dim_out K i h p]) 0
  have rf := fin R (fun i h => by
    have := ModuleCat.isZero_iff_subsingleton.mp h
    simp [R,Module.rankAtStalk_eq_zero_of_subsingleton]) 1
  have cf := fin C (fun i h => by
    have := ModuleCat.isZero_iff_subsingleton.mp (h.of_epi (cokernel.π (K.d (i-1) i)))
    simp [C,Ideal.Fiber,finrank_zero_of_subsingleton])
  have cf₀ := cf 0
  simp only [add_zero] at hf cf₀
  have he : (∑ᶠ i, (sign i * H i + sign i * R (i+1))) =
      ∑ᶠ i, (sign i * C i + sign i * C (i+1)) :=
    finsum_congr fun i => by rw [← mul_add,eq, mul_add]
  rw [finsum_add_distrib hf rf,finsum_add_distrib cf₀ (cf 1),shiftSum,shiftSum] at he
  change (∑ᶠ i, sign i * H i) = ∑ᶠ i, sign i * R i
  omega

theorem euler : Specs.GeoVolumeTwo.ModPerfect.euler.{u} := by
  intro A _ K hK
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  obtain ⟨a,b,hb⟩ := hK.1
  have h : ∀ᶠ q in 𝓝 p, ∀ i ∈ Finset.Icc a b, rankAtStalk (K.X i) q = rankAtStalk (K.X i) p := by
    rw [eventually_all_finset]
    intro i _
    obtain ⟨hf,hp⟩ := hK.2 i
    exact (Module.isLocallyConstant_rankAtStalk (R := A) (M := K.X i)).eventually_eq p
  filter_upwards [h] with q hq
  refine (euler_eq K hK q).trans (Eq.trans ?_ (euler_eq K hK p).symm)
  apply finsum_congr
  intro i
  by_cases hi : i ∈ Finset.Icc a b
  · rw [hq i hi]
  · simp only [Finset.mem_Icc] at hi
    have := ModuleCat.isZero_iff_subsingleton.mp (hb i (by omega))
    simp [Module.rankAtStalk_eq_zero_of_subsingleton]

private lemma chi_single (K : Cochain A) (p : PrimeSpectrum A)
    (hq : ∀ i : ℤ, i ≠ 0 → fiberDimension K i p = 0) :
    (∑ᶠ i : ℤ, sign i * (fiberDimension K i p : ℤ)) = ↑(fiberDimension K 0 p) := by
  rw [finsum_eq_single _ 0 (fun i hi => by simp [hq i hi])]
  simp [sign]

open Specs.GeoVolumeTwo.ModPerfect (concentrated)

theorem locus : Specs.GeoVolumeTwo.ModPerfect.locus.{u} := by
  intro A _ K hK r
  rw [isOpen_iff_mem_nhds]
  intro p hp
  change concentrated K r p at hp
  obtain ⟨a,b,hb⟩ := hK.1
  have h : ∀ᶠ q in 𝓝 p, ∀ i ∈ Finset.Icc a b, i ≠ 0 → fiberDimension K i q = 0 := by
    rw [eventually_all_finset]
    intro i _
    by_cases hi : i = 0
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    filter_upwards [upper K hK i p 1 (by dsimp only; rw [hp.2 i hi]; decide)] with q hq
    exact fun _ => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hq)
  filter_upwards [h,(euler K hK).eventually_eq p] with q hq he
  have hq' (i : ℤ) (hi : i ≠ 0) : fiberDimension K i q = 0 := by
    by_cases hmem : i ∈ Finset.Icc a b
    · exact hq i hmem hi
    simp only [Finset.mem_Icc] at hmem
    exact dim_out K i (hb i (by omega)) q
  exact ⟨(Int.ofNat_inj.mp ((chi_single K q hq').symm.trans (he.trans (chi_single K p hp.2)))).trans hp.1,hq'⟩

open scoped TensorProduct
private lemma free_mul (M : Type u) [AddCommGroup M] [Module A M] (t s : A)
    [Module.Free (Localization.Away t) (LocalizedModule.Away t M)] :
    Module.Free (Localization.Away (s*t)) (LocalizedModule.Away (s*t) M) := by
  let B := Localization.Away t
  let D := Localization.Away (s*t)
  have hs : IsUnit (algebraMap A D t) := IsLocalization.Away.isUnit_of_dvd (s*t) (dvd_mul_left _ _)
  let : Algebra B D := (IsLocalization.Away.lift (S := B) t hs).toAlgebra
  have : IsScalarTower A B D :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq t hs x).symm
  have : Module.Free B (B ⊗[A] M) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct (.powers t) M)
  exact Module.Free.of_equiv ((TensorProduct.AlgebraTensorModule.cancelBaseChange A B D D M).trans
    (LocalizedModule.equivTensorProduct (.powers (s*t)) M).symm)

open private GeoVolumeTwo.CohBase.common from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CohBase
theorem freeTerms : Specs.GeoVolumeTwo.ModPerfect.freeTerms.{u} := by
  intro A _ K hK p
  obtain ⟨⟨a,b,hb⟩,hp⟩ := hK
  apply GeoVolumeTwo.CohBase.common p (Finset.Icc a b)
    (fun i d => Module.Free (Localization.Away d) (LocalizedModule.Away d (K.X i)))
  · intro i
    obtain ⟨hf,hp'⟩ := hp i
    have : p ∈ Module.freeLocus A (K.X i) := by rw [Module.freeLocus_eq_univ]; trivial
    have : Module.Free (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl (K.X i)) := this
    obtain ⟨d,hd,hd',_⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
      p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl (K.X i)) (Localization.AtPrime p.asIdeal)
    exact ⟨d,hd,hd'⟩
  · intro i hi t
    simp only [Finset.mem_Icc] at hi
    have := ModuleCat.isZero_iff_subsingleton.mp (hb i (by omega))
    exact Module.Free.of_equiv (LocalizedModule.equivTensorProduct (.powers t) (K.X i)).symm
  · intro i t ht r
    exact free_mul _ _ _

open private SchemeFoundations.PerfectComplex.finite_homology from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PerfectComplexFiberDimensions
open SchemeFoundations.PerfectComplex (baseChange)

private lemma exact_fiber (K : Cochain A) (hK : BoundedFiniteProjective K)
    (p : PrimeSpectrum A) (i : ℤ) (hi : fiberDimension K i p = 0) :
    (SchemeFoundations.PerfectComplex.baseChange (algebraMap A p.asIdeal.ResidueField) K).ExactAt i := by
  let k := p.asIdeal.ResidueField
  let L := SchemeFoundations.PerfectComplex.baseChange (algebraMap A k) K
  have hL := SchemeFoundations.PerfectComplex.boundedFiniteProjective_baseChange (algebraMap A k) K hK
  have : Module.Finite k (L.sc i).X₂ := (hL.2 i).1
  have : Module.Finite k (L.homology i) := SchemeFoundations.PerfectComplex.finite_homology (L.sc i)
  rw [HomologicalComplex.exactAt_iff_isZero_homology,ModuleCat.isZero_iff_subsingleton]
  change Subsingleton (L.homology i)
  have h := (Module.finrank_eq_zero_iff (R := k) (M := L.homology i)).mp hi
  have h0 (x : L.homology i) : x = 0 := by
    obtain ⟨a,ha,hax⟩ := h x
    exact (smul_eq_zero.mp hax).resolve_left ha
  exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩

private def zeroIso (K : Cochain A) (hz : ∀ i j, K.d i j = 0) (i : ℤ) :
    K.X i ≅ K.homology i :=
  let S := K.sc i
  haveI : IsIso S.iCycles := S.leftHomologyData.isIso_i (hz _ _)
  (asIso S.iCycles).symm ≪≫ S.asIsoHomologyπ (hz _ _)

private lemma projects (K : Cochain A) (hK : BoundedFiniteProjective K) (p : PrimeSpectrum A)
    (h : ∀ i : ℤ, i ≠ 0 → fiberDimension K i p = 0) :
    ∃ c : A, c ∉ p.asIdeal ∧
      ∀ {B : Type u} [CommRing B] (φ : A →+* B), IsUnit (φ c) →
        ∀ i, Module.Finite B ((SchemeFoundations.PerfectComplex.baseChange φ K).homology i) ∧
          Module.Projective B ((SchemeFoundations.PerfectComplex.baseChange φ K).homology i) ∧
          (i ≠ 0 → IsZero ((SchemeFoundations.PerfectComplex.baseChange φ K).homology i)) := by
  obtain ⟨c,hc,H⟩ := CohBase.restrictDegrees K hK p
  refine ⟨c,hc,?_⟩
  intro B _ φ hu
  obtain ⟨L,hL,hz,i,r,hir,⟨hri⟩⟩ := H φ hu
  have z (j) (hj : j ≠ 0) := hz j (exact_fiber K hK p j (h j hj))
  have hd (j k) : L.d j k = 0 := by
    by_cases hj : j = 0
    · by_cases hk : k = 0
      · exact L.shape _ _ (show ¬j+1 = k by omega)
      exact (z k hk).eq_of_tgt _ _
    exact (z j hj).eq_of_src _ _
  let e : HomotopyEquiv L (SchemeFoundations.PerfectComplex.baseChange φ K) := ⟨i,r,.ofEq hir,hri⟩
  intro j
  let u := zeroIso L hd j ≪≫ e.toHomologyIso j
  obtain ⟨hf,hp⟩ := hL.2 j
  exact ⟨Module.Finite.equiv u.toLinearEquiv,Module.Projective.of_equiv u.toLinearEquiv,
    fun hj => (z j hj).of_iso u.symm⟩

private lemma rank_extend {B : Type u} [CommRing B] [Algebra A B] (M : ModuleCat.{u} A)
    [Module.Finite A M] [Module.Projective A M] (q : PrimeSpectrum B) :
    rankAtStalk ((extend (algebraMap A B)).obj M) q =
    rankAtStalk M (q.comap (algebraMap A B)) := by
  refine Eq.trans ?_ (Module.rankAtStalk_baseChange (M := M) q)
  exact congrArg (fun alg : Algebra A B =>
    letI := alg
    rankAtStalk (B ⊗[A] M) q) (toAlgebra_algebraMap (R := A) (S := B))

theorem sections : Specs.GeoVolumeTwo.ModPerfect.sections.{u} := by
  intro A _ K hK r p hp
  obtain ⟨c,hc,H⟩ := projects K hK p hp.2
  obtain ⟨_,⟨_,⟨d,rfl⟩,rfl⟩,hd,hu⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp (locus K hK r)
  let B := Localization.Away (c*d)
  let φ := algebraMap A B
  let L := SchemeFoundations.PerfectComplex.baseChange φ K
  have hL := SchemeFoundations.PerfectComplex.boundedFiniteProjective_baseChange φ K hK
  have hl := H φ (IsLocalization.Away.isUnit_of_dvd (c*d) (dvd_mul_right _ _))
  have pr (i) := (hl i).2.1
  have bc {D : Type u} [CommRing D] (g : B →+* D) (i : ℤ) :=
    isIso_cohomology_comparison_of_projective g L hL pr i
  refine ⟨c*d,p.isPrime.mul_notMem hc hd,(hl 0).1,pr 0,?_,fun g => bc g 0⟩
  intro q
  let t := q.comap φ
  have ht : concentrated K r t := by
    apply hu
    have h : t ∈ (PrimeSpectrum.basicOpen (c*d) : Set (PrimeSpectrum A)) := by
      rw [← PrimeSpectrum.localization_away_comap_range B]
      exact ⟨q,rfl⟩
    rw [PrimeSpectrum.basicOpen_mul] at h
    exact h.2
  let k := q.asIdeal.ResidueField
  let g := algebraMap B k
  have hdim (i) : finrank k ((extend g).obj (L.homology i)) = fiberDimension L i q := by
    have := bc g i
    exact (asIso (comparison g (L.sc i))).toLinearEquiv.finrank_eq
  have hz (i : ℤ) (hi : i ≠ 0) : fiberDimension L i q = 0 := by
    have := ModuleCat.isZero_iff_subsingleton.mp ((extend g).map_isZero ((hl i).2.2 hi))
    rw [← hdim]
    exact finrank_zero_of_subsingleton
  have hchi : fiberDimension L 0 q = fiberDimension K 0 t := by
    apply Int.ofNat_inj.mp
    rw [← chi_single L q hz, ← chi_single K t ht.2, euler_eq L hL, euler_eq K hK]
    apply finsum_congr
    intro i
    obtain ⟨hf,hp'⟩ := hK.2 i
    exact congrArg (fun n : ℕ => sign i * (n : ℤ)) (rank_extend (K.X i) q)
  have : Module.Finite B (L.homology 0) := (hl 0).1
  have : Module.Projective B (L.homology 0) := pr 0
  change rankAtStalk (L.homology 0) q = r
  rw [Module.rankAtStalk_eq,← ht.1,← hchi,← hdim]
  exact (SchemeFoundations.PerfectComplex.finrank_extend_algebraMap (B := k) (L.homology 0)).symm

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard
private lemma liftMap {K L D : Cochain A} (hK : BoundedFiniteProjective K)
    (f : K ⟶ D) (h : L ⟶ D) [QuasiIso h] :
    ∃ t : K ⟶ L, Nonempty (Homotopy (t ≫ h) f) := by
  obtain ⟨a,b,hb⟩ := hK.1
  have : K.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi => hb i (.inr hi)
  have (i : ℤ) : CategoryTheory.Projective (K.X i) := by
    have := (hK.2 i).2
    infer_instance
  have := CochainComplex.isKProjective_of_projective K b
  let π := HomotopyCategory.quotient (ModuleCat.{u} A) (.up ℤ)
  have : IsIso (Qh.map (π.map h)) := by
    change IsIso ((π ⋙ Qh).map h)
    exact NatIso.isIso_map_iff (quotientCompQhIso _) h |>.mpr inferInstance
  obtain ⟨s,hs⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K (π.obj L)).surjective
    (Qh.map (π.map f) ≫ inv (Qh.map (π.map h)))
  refine ⟨π.preimage s, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  change π.map (_ ≫ h) = π.map f
  rw [π.map_comp,π.map_preimage]
  apply (CochainComplex.IsKProjective.Qh_map_bijective K (π.obj D)).injective
  rw [Functor.map_comp,hs,Category.assoc,IsIso.inv_hom_id,Category.comp_id]

section Face
open AlgebraicGeometry Specs.SchemeFoundations.ProperPerfectCohomologyModel
open SchemeFoundations.ProperPerfectCohomologyModel
open Specs.GeoVolumeTwo.ModPerfect (Model faceMap)
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

set_option backward.isDefEq.respectTransparency false in
private lemma model_exists {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}}
    (p : X ⟶ Spec A) [IsProper p] {k : ℕ} (U : ULift.{u} (Fin k) → X.Opens)
    (hU : (⨆ j, U j) = ⊤) (ha : ∀ j, IsAffineOpen (U j)) (F : X.Modules)
    (hf : Specs.SchemeFoundations.CoherentModules.IsCoherent F) (ht : RelativelyFlat p F) :
    ∃ (K : Cochain (↑A)) (f : K ⟶ (groundCech p U F).obj), Model _ K f := by
  have := coherent_isQuasicoherent hf
  have hi := SchemeFoundations.AffineCoverCohomology.affineIntersections p U ha
  obtain ⟨K,f,hb,hp,hq,ht'⟩ := exists_perfect_cech_complex p F hf U hU hi
    (fun n e => flat_affine_sections p F ht (hi n e))
  exact ⟨K,f,⟨⟨0,k,hb⟩,hp⟩,hq,ht'⟩

theorem faces : Specs.GeoVolumeTwo.ModPerfect.faces.{u} := by
  intro A _ X Y p _ q _ g _ w k U hU ha F G hf ht hg hs C D
  refine ⟨model_exists p U hU ha F hf ht,
    model_exists q (pullCover g U) (g.iSup_preimage_eq_top hU)
      (fun j => (ha j).preimage g) G hg hs,?_⟩
  intro K L f h hK hL
  have := hL.2.1
  obtain ⟨t,⟨H⟩⟩ := liftMap hK.1 (f ≫ faceMap p q g w U F) h
  refine ⟨t,⟨H⟩,?_⟩
  intro B φ
  rw [← Functor.map_comp,← Functor.map_comp]
  exact ⟨(extension φ).mapHomotopy H⟩
end Face

section Reduction
open Homotopy
open private GeoVolumeTwo.CohBase.map_scaled GeoVolumeTwo.CohBase.dd from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CohBase

/-- The scaled projection onto the contractible summands acts as c
on the differential of the specified fibre. -/
private lemma scaledProjection (K : Cochain A) (hK : BoundedFiniteProjective K)
    (p : PrimeSpectrum A) :
    ∃ c : A, c ∉ p.asIdeal ∧ ∃ e : K ⟶ K, e ≫ e = c • e ∧
      Nonempty (Homotopy e 0) ∧
      let F := extend (algebraMap A p.asIdeal.ResidueField)
      ∀ i j, F.map (e.f i) ≫ F.map (K.d i j) =
        algebraMap A p.asIdeal.ResidueField c • F.map (K.d i j) := by
  obtain ⟨c,hc,h,hd,hs,hf,_⟩ := CohBase.cancellation K hK p
  let w : ∀ i j, (ComplexShape.up ℤ).Rel j i → (K.X i ⟶ K.X j) :=
    fun i j _ => ModuleCat.ofHom (h j i)
  let e : K ⟶ K := nullHomotopicMap' w
  have ew (i j : ℤ) (hij : i+1 = j) :
      e.f i = K.d i j ≫ ModuleCat.ofHom (h i j) +
        ModuleCat.ofHom (h (i-1) i) ≫ K.d (i-1) i :=
    nullHomotopicMap'_f (show i-1+1 = i by omega) hij w
  refine ⟨c,hc,e,?_,⟨nullHomotopy' w⟩,?_⟩
  · apply HomologicalComplex.hom_ext
    intro j
    have hi : j-1+1 = j := by omega
    have E (x : K.X j) : e.f j x =
        h j (j+1) (K.d j (j+1) x) + K.d (j-1) j (h (j-1) j x) := by
      rw [ew j _ rfl]
      rfl
    ext x
    change e.f j (e.f j x) = c • e.f j x
    rw [E,E,map_add,GeoVolumeTwo.CohBase.dd,add_zero,map_add,hs _ _ _ hi rfl,
      zero_add, hd _ _ hi,hd _ _ rfl,map_smul,smul_add]
  · intro F i j
    by_cases hij : i+1 = j
    · rw [ew i j hij,F.map_add,Preadditive.add_comp,← F.map_comp,
        ← F.map_comp,Category.assoc _ (K.d (i-1) i),K.d_comp_d,comp_zero,F.map_zero,add_zero,
        F.map_comp,F.map_comp]
      let k := p.asIdeal.ResidueField
      let Q (alg : Algebra A k) : Prop :=
        letI := alg
        (K.d i j).hom.baseChange k ∘ₗ ((h i j).baseChange k ∘ₗ
          (K.d i j).hom.baseChange k) = (algebraMap A k c) • (K.d i j).hom.baseChange k
      have H : Q (inferInstance : Algebra A k) := by
        change _ = algebraMap A k c • (K.d i j).hom.baseChange k
        rw [IsScalarTower.algebraMap_smul]
        exact hf i j hij
      apply ModuleCat.hom_ext
      exact (congrArg Q (toAlgebra_algebraMap (R := A) (S := k))).mpr H
    · rw [K.shape _ _ hij,F.map_zero,comp_zero,smul_zero]

variable {B D : Type u} [CommRing B] [CommRing D]
private lemma transfer (φ : A →+* B) (ψ : B →+* D) (c : A) (K : Cochain A) (e : K ⟶ K)
    (i j : ℤ)
    (H : let F := extend (ψ.comp φ)
         F.map (e.f i) ≫ F.map (K.d i j) = ψ (φ c) • F.map (K.d i j)) :
    let G := extend φ ⋙ extend ψ
    G.map (e.f i) ≫ G.map (K.d i j) = ψ (φ c) • G.map (K.d i j) := by
  let v : extend (ψ.comp φ) ≅ extend φ ⋙ extend ψ := ModuleCat.extendScalarsComp φ ψ
  intro G
  rw [← cancel_epi (v.hom.app (K.X i)),← Category.assoc,← v.hom.naturality,
    Category.assoc,← v.hom.naturality,← Category.assoc,H,Linear.smul_comp,
    Linear.comp_smul,v.hom.naturality]

private lemma reduce (K : Cochain B) (hK : BoundedFiniteProjective K)
    (E : K ⟶ K) (he : E ≫ E = E) (ht : Homotopy E 0)
    (ψ : B →+* D) (hd : ∀ i j, (extend ψ).map (E.f i) ≫ (extend ψ).map (K.d i j) =
      (extend ψ).map (K.d i j)) :
    ∃ L : Cochain B, BoundedFiniteProjective L ∧
      (∀ i j, (SchemeFoundations.PerfectComplex.baseChange ψ L).d i j = 0) ∧
      ∃ (a : L ⟶ K) (b : K ⟶ L), a ≫ b = 𝟙 L ∧ Nonempty (Homotopy (b ≫ a) (𝟙 _)) := by
  obtain ⟨L,a,b,hab,hba⟩ := IsIdempotentComplete.idempotents_split K _
    (Idempotents.idem_of_id_sub_idem E he)
  have split (i) : a.f i ≫ b.f i = 𝟙 _ := HomologicalComplex.congr_hom hab i
  have kill (i) : a.f i ≫ E.f i = 0 := by
    have h : b.f i ≫ a.f i = 𝟙 _ - E.f i := HomologicalComplex.congr_hom hba i
    have e := congrArg (fun z => a.f i ≫ z) h
    simp only [← Category.assoc,split,Category.id_comp,Preadditive.comp_sub,Category.comp_id] at e
    exact sub_eq_self.mp e.symm
  refine ⟨L,⟨?_,?_⟩,?_,a,b,hab,?_⟩
  · obtain ⟨l,r,h⟩ := hK.1
    refine ⟨l,r,fun i hi => ?_⟩
    rw [IsZero.iff_id_eq_zero,← split i,(h i hi).eq_of_src (b.f i) 0,comp_zero]
  · intro i
    obtain ⟨hf,hp⟩ := hK.2 i
    have s : Function.LeftInverse (b.f i).hom (a.f i).hom :=
      fun x => ConcreteCategory.congr_hom (split i) x
    exact ⟨Module.Finite.of_surjective (b.f i).hom s.surjective,
      Module.Projective.of_split (a.f i).hom (b.f i).hom (LinearMap.ext s)⟩
  · intro i j
    let F := extend ψ
    have h : L.d i j = a.f i ≫ K.d i j ≫ b.f j := by
      rw [← Category.assoc,a.comm,Category.assoc,split,Category.comp_id]
    change F.map (L.d i j) = 0
    rw [h,F.map_comp,F.map_comp,← hd i j,← Category.assoc,← Category.assoc,
      ← F.map_comp,kill,F.map_zero,zero_comp,zero_comp]
  · rw [hba]
    refine ⟨Homotopy.symm (Homotopy.equivSubZero.symm ?_)⟩
    rw [sub_sub_cancel]
    exact ht

open private GeoVolumeTwo.CohBase.map_scalar from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CohBase
theorem minimal : Specs.GeoVolumeTwo.ModPerfect.minimal.{u} := by
  intro A _ K hK p
  obtain ⟨c,hc,e,he,⟨ht⟩,hd⟩ := scaledProjection K hK p
  let B := Localization.Away c
  let φ := algebraMap A B
  have hu : IsUnit (algebraMap A p.asIdeal.ResidueField c) :=
    isUnit_iff_ne_zero.mpr (mt Ideal.algebraMap_residueField_eq_zero.mp hc)
  let ψ := IsLocalization.Away.lift (S := B) c hu
  have hp : ψ.comp φ = algebraMap A p.asIdeal.ResidueField := IsLocalization.Away.lift_comp c hu
  obtain ⟨b,hb⟩ := (IsLocalization.Away.algebraMap_isUnit (S := B) c).exists_left_inv
  let G := (extend φ).mapHomologicalComplex (.up ℤ)
  let E := b • G.map e
  have hi : E ≫ E = E := by
    unfold E
    rw [Linear.smul_comp,Linear.comp_smul,← G.map_comp,he,GeoVolumeTwo.CohBase.map_scaled,
      ← mul_smul b (φ c),show b * φ c = 1 from hb,one_smul]
  have hE : Homotopy E 0 := by
    have H : Homotopy (G.map e) (G.map 0) := (extend φ).mapHomotopy ht
    rw [G.map_zero] at H
    simpa only [smul_zero] using H.smul b
  have hD (i j) : (extend ψ).map (E.f i) ≫ (extend ψ).map ((G.obj K).d i j) =
      (extend ψ).map ((G.obj K).d i j) := by
    have aux := transfer φ ψ c K e i j (by
      change (extend (ψ.comp φ)).map (e.f i) ≫ (extend (ψ.comp φ)).map (K.d i j) =
        (ψ.comp φ) c • (extend (ψ.comp φ)).map (K.d i j)
      rw [hp]
      exact hd i j)
    change (extend ψ).map (b • (extend φ).map (e.f i)) ≫
      (extend φ ⋙ extend ψ).map (K.d i j) = _
    simp only [Functor.comp_map] at aux
    rw [GeoVolumeTwo.CohBase.map_scalar,Linear.smul_comp,Functor.comp_map,aux,← mul_smul,
      ← map_mul,show b * φ c = 1 from hb,map_one,one_smul]
    rfl
  obtain ⟨L,hL,H⟩ := reduce (G.obj K)
    (SchemeFoundations.PerfectComplex.boundedFiniteProjective_baseChange φ K hK) E hi hE ψ hD
  exact ⟨c,hc,ψ,L,hp,hL,H⟩
end Reduction

section Geometric
open AlgebraicGeometry Specs.SchemeFoundations.ProperPerfectCohomologyModel
open SchemeFoundations.ProperPerfectCohomologyModel
open Specs.GeoVolumeTwo.ModPerfect (faceMap)
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open HomologicalComplex
set_option backward.isDefEq.respectTransparency false
variable {R S : CommRingCat.{u}} {X Y Z : Scheme.{u}}

private lemma doublePull (p : X ⟶ Spec R) (q : Y ⟶ Spec R) (r : Z ⟶ Spec S)
    (φ : R ⟶ S) (g : Y ⟶ X) (b : Z ⟶ Y) (w : g ≫ p = q)
    (wb : b ≫ q = r ≫ Spec.map φ) (wc : (b ≫ g) ≫ p = r ≫ Spec.map φ)
    {k : ℕ} (U : ULift.{u} (Fin k) → X.Opens)
    {F : X.Modules} {G : Y.Modules} {H : Z.Modules}
    (α : F ⟶ (Scheme.Modules.pushforward g).obj G)
    (β : G ⟶ (Scheme.Modules.pushforward b).obj H)
    (n : ℕ) (x : (cechNat p U F).X n) :
    let γ := α ≫ (Scheme.Modules.pushforward g).map β ≫
      (Scheme.Modules.pushforwardComp b g).hom.app H
    (cechRestriction φ q r b wb (pullCover g U) (F := G) (G := H) β).f n
      ((cechRestriction (𝟙 R) p q g (by simp [w]) U (F := F) (G := G) α).f n x) =
      (cechRestriction φ p r (b ≫ g) wc U (F := F) (G := H) γ).f n x := by
  intro γ
  funext e
  unfold cechRestriction
  rw [cechPullback_apply,cechPullback_apply,cechPullback_apply]
  let i := pullbackToIntersection (X := Over.mk p) (Y := Over.mk q) g U e
  let j := pullbackToIntersection (X := Over.mk q) (Y := Over.mk r) b (pullCover g U) e
  let l := pullbackToIntersection (X := Over.mk p) (Y := Over.mk r) (b ≫ g) U e
  let W := tupleOpen U e
  have h := PresheafOfModules.naturality_apply β.val i.op (α.app W (x e))
  change β.app (tupleOpen (pullCover g U) e) (G.presheaf.map i.op (α.app W (x e))) =
    H.presheaf.map ((TopologicalSpace.Opens.map b.base).map i).op (γ.app W (x e)) at h
  refine (congrArg (fun v => H.presheaf.map j.op v) h).trans ?_
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  exact congrArg (fun f => H.presheaf.map f (γ.app W (x e))) (Subsingleton.elim _ _)

private lemma adj_pre (φ : R ⟶ S) {M N : ModuleCat.{u} R} {P : ModuleCat.{u} S}
    (f : M ⟶ N) (a : (extension φ).obj N ⟶ P) :
    (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv M P ((extension φ).map f ≫ a) =
      f ≫ (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv N P a :=
  Adjunction.homEquiv_naturality_left _ _ _

open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
set_option maxHeartbeats 700000 in
theorem faceSections : Specs.GeoVolumeTwo.ModPerfect.faceSections.{u} := by
  intro A B X Y p q _ g _ w k U ha F G hg φ T b H α β γ
  have := coherent_isQuasicoherent hg
  obtain ⟨e,he⟩ := exists_cech_base_tensor q T G (pullCover g U)
    (SchemeFoundations.AffineCoverCohomology.affineIntersections q (pullCover g U)
      (fun j => (ha j).preimage g))
  refine ⟨e,he,?_⟩
  intro n
  specialize he n
  dsimp only [faceMap,comp_f,Functor.mapHomologicalComplex_map_f] at *
  have hn : intEmbedding.f n = (n : ℤ) := by simp [intEmbedding]
  rw [extendMap_f _ _ hn]
  simp only [Functor.map_comp,Category.assoc]
  rw [← Category.assoc,← Functor.map_comp,Iso.inv_hom_id,(extension φ).map_id,Category.id_comp,adj_pre]
  erw [he]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact doublePull p q T.structureMap φ g b w T.cartesian.w
    (by rw [Category.assoc,w]; exact T.cartesian.w) U (F := F) (G := G) (H := H) α β n x
end Geometric
end GeoVolumeTwo.ModPerfect
