import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Multiplicity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Filtration
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_05_Dimension
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Instances.Rat

namespace JointGeometry.GEO02.Multiplicity

open Specs.JointGeometry.GEO02.GradedPieces (polynomialPiece idealQuotientPiece)
open Specs.JointGeometry.GEO02.Filtration (GradedPrimeFiltration localLength)
open Specs.JointGeometry.GEO02.C04_05_Dimension (standardFieldHilbertFunction)
open _root_.P103.Graded _root_.P103.HilbertSerreDimension
open _root_.P103.HilbertSerreLength
open _root_.P103.Specs.Ch06.LinearGradedNormalization (Connected)
open scoped BigOperators

noncomputable section

abbrev multiplicityAt := Specs.JointGeometry.GEO02.Multiplicity.multiplicityAt

private theorem eventuallyPolynomial_unique {h : ℤ → ℤ} {P Q : Polynomial ℚ}
    (hP : EventuallyPolynomial h P) (hQ : EventuallyPolynomial h Q) : P = Q := by
  obtain ⟨A, hA⟩ := hP
  obtain ⟨B, hB⟩ := hQ
  apply Polynomial.eq_of_infinite_eval_eq
  let f : ℕ → ℚ := fun j => ((max A B + (j : ℤ) : ℤ) : ℚ)
  have hf : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    exact_mod_cast add_left_cancel (Int.cast_injective hij)
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨j, rfl⟩
  exact (hA _ (by omega)).symm.trans (hB _ (by omega))

private theorem leadingCoeff_pos {h : ℤ → ℤ} {P : Polynomial ℚ} (hP : P ≠ 0)
    (he : EventuallyPolynomial h P) (hn : ∀ j, 0 ≤ h j) :
    0 < P.leadingCoeff := by
  obtain ⟨J, hJ⟩ := he
  by_cases hd : P.natDegree = 0
  · have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hv := hJ J le_rfl
    rw [hC, Polynomial.eval_C] at hv
    rw [Polynomial.leadingCoeff, hd]
    have hn' : (0 : ℚ) ≤ (h J : ℚ) := by exact_mod_cast hn J
    refine (hv ▸ hn').lt_of_ne' (fun heq => hP ?_)
    calc
      P = Polynomial.C (P.coeff 0) := hC
      _ = 0 := by rw [heq, Polynomial.C_0]
  · by_contra! hc
    have hdeg := Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
    have hlim := P.tendsto_atBot_of_leadingCoeff_nonpos hdeg hc
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_atBot (0 : ℚ))
    let j := max J ⌈B⌉
    have hj : B ≤ (j : ℚ) := (Int.le_ceil B).trans (by exact_mod_cast le_max_right J ⌈B⌉)
    have hneg := hB _ hj
    rw [← hJ j (le_max_left _ _)] at hneg
    exact (not_lt_of_ge (by exact_mod_cast hn j : (0 : ℚ) ≤ (h j : ℚ))) hneg

private theorem gradedHilbertPolynomial {k R M : Type*} [Field k] [CommRing R] [Nontrivial R]
    [Algebra k R] [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [Module.Finite R M] [Nontrivial M] (G : NonnegativeGrading R) (U : ModuleGrading G M)
    (h₀ : Connected k G) (hstd : Specs.P103.Graded.standardValue G) :
    ∃ (d : ℕ) (P : Polynomial ℚ),
      Module.supportDim R M = (d : WithBot ℕ∞) ∧
      EventuallyPolynomial (fieldHilbertFunction k G U h₀) P ∧
      (d = 0 → P = 0) ∧
      (0 < d → P ≠ 0 ∧ P.natDegree = d - 1 ∧
        ∃ e : ℕ, 0 < e ∧ multiplicityAt d P = (e : ℚ)) := by
  obtain ⟨_, d, b, p, Q, hdim, hp, hred, hQ, hz, _⟩ :=
    _root_.P103.HilbertSerreDimension.hilbert_serre k G U h₀ hstd
  have he := rationalPresentation_eventually _ _ _ _ hp
  have hPQ := eventuallyPolynomial_unique he hQ
  refine ⟨d, presentationPolynomial b p d, ?_, he, ?_, ?_⟩
  · rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
    exact hdim
  · intro hd
    exact hPQ.trans (hz hd).1
  · intro hd
    have hnum := hred.resolve_left (Nat.ne_of_gt hd)
    obtain ⟨hP, hdeg, hlead⟩ := presentationPolynomial_degree b p d hd hnum
    have hpos := leadingCoeff_pos hP he (fun j => Int.natCast_nonneg _)
    have heq : multiplicityAt d (presentationPolynomial b p d) = ((p.eval 1 : ℤ) : ℚ) := by
      change ((d - 1).factorial : ℚ) * _ = _
      rw [← hdeg, ← Polynomial.leadingCoeff, hlead, hdeg]
      have hf : ((d - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (d - 1)
      field_simp
    have hpPos : 0 < p.eval 1 := by
      have hpPosQ : (0 : ℚ) < ((p.eval 1 : ℤ) : ℚ) := by
        rw [← heq]
        exact mul_pos (by exact_mod_cast Nat.factorial_pos (d - 1))
          (by rwa [← hdeg, ← Polynomial.leadingCoeff])
      exact_mod_cast hpPosQ
    refine ⟨hP, hdeg, (p.eval 1).toNat, by omega, heq.trans ?_⟩
    exact_mod_cast (Int.toNat_of_nonneg hpPos.le).symm


private theorem grading_eq_of_piece_eq {R : Type*} [CommRing R] {G H : NonnegativeGrading R}
    (h : G.piece = H.piece) : G = H := by
  cases G with
  | mk P gP hP =>
    cases H with
    | mk Q gQ hQ =>
      change P = Q at h
      subst Q
      congr
      cases gP
      cases gQ
      congr
      exact Subsingleton.elim _ _

section Filtration

variable {k : Type*} [Field k] {n : ℕ} {M : Type*}
  [AddCommGroup M] [Module (Specs.JointGeometry.GEO02.ModuleDefs.Polynomial k n) M] [Module k M]
  [IsScalarTower k (Specs.JointGeometry.GEO02.ModuleDefs.Polynomial k n) M] [Module.Finite (Specs.JointGeometry.GEO02.ModuleDefs.Polynomial k n) M]
  {G : NonnegativeGrading (Specs.JointGeometry.GEO02.ModuleDefs.Polynomial k n)} {U : ModuleGrading G M}

private def stageGrading (F : GradedPrimeFiltration G U) (i : Fin (F.length + 1)) :
    ModuleGrading G (F.stage i) :=
  submoduleGrading G U _ (fun j m hm => F.stage_homogeneous i m hm j)

private theorem filtrationStepHilbertFunction (F : GradedPrimeFiltration G U)
    (h₀ : Connected k G) (hstd : Specs.P103.Graded.standardValue G)
    (hG : ∀ j, G.piece j = (polynomialPiece k n j).toAddSubgroup)
    (i : Fin F.length) (j : ℤ) :
    fieldHilbertFunction k G (stageGrading F i.succ) h₀ j =
      fieldHilbertFunction k G (stageGrading F i.castSucc) h₀ j +
        standardFieldHilbertFunction (F.prime i).asIdeal (j - F.shift i) := by
  let R := Specs.JointGeometry.GEO02.ModuleDefs.Polynomial k n
  let A := fieldComponent k G (stageGrading F i.castSucc) h₀ j
  let B := fieldComponent k G (stageGrading F i.succ) h₀ j
  let C := idealQuotientPiece (F.prime i).asIdeal (j - F.shift i)
  let g := F.toPrimeFiltration.projection i
  have hj : j - F.shift i + F.shift i = j := sub_add_cancel _ _
  have himage (z : R ⧸ (F.prime i).asIdeal) :
      (∃ x : B, g x = z) ↔ z ∈ C := by
    have h := F.factor_graded i (j - F.shift i) z
    rw [hj, hG] at h
    constructor
    · rintro ⟨x, rfl⟩
      exact Submodule.mem_map.mpr (h.mp ⟨x, x.2, rfl⟩)
    · intro hz
      obtain ⟨x, hx, hz'⟩ := h.mpr (Submodule.mem_map.mp hz)
      exact ⟨⟨x, hx⟩, hz'⟩
  let f : B →ₗ[k] C := ((g.restrictScalars k).domRestrict B).codRestrict C
    (fun x => (himage (g x)).mp ⟨x, rfl⟩)
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨x, hx⟩ := (himage (z : R ⧸ (F.prime i).asIdeal)).mpr z.2
    exact ⟨x, Subtype.ext hx⟩
  let incl := F.toPrimeFiltration.inclusion (Fin.castSucc_le_succ i)
  let l : A →ₗ[k] B := ((incl.restrictScalars k).domRestrict A).codRestrict B
    (fun x => x.2)
  have hinj : Function.Injective l := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : B => ((z : F.stage i.succ) : M)) h
  have hker : LinearMap.range l = LinearMap.ker f := by
    ext x
    change (∃ y, l y = x) ↔ f x = 0
    have hExact := (F.toPrimeFiltration.step_shortExact i).2.1
    rw [show f x = 0 ↔ g x = 0 from ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext (by exact h)⟩]
    rw [hExact x]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, hy⟩
      have hmem : ((y : F.stage i.castSucc) : M) ∈ U.piece j := by
        change (((incl y : F.stage i.succ)) : M) ∈ U.piece j
        rw [hy]
        exact x.2
      exact ⟨⟨y, hmem⟩, Subtype.ext hy⟩
  let : Module.Finite k B :=
    (_root_.P103.HilbertSerreDimension.finite_components k G (stageGrading F i.succ) h₀ hstd).1 j
  have hdim := LinearMap.finrank_range_add_finrank_ker (K := k) (V := B) (V₂ := C) f
  rw [← hker, LinearMap.finrank_range_of_inj hinj, LinearMap.range_eq_top.mpr hsurj,
    finrank_top, add_comm] at hdim
  change (Module.finrank k B : ℤ) = (Module.finrank k A : ℤ) + (Module.finrank k C : ℤ)
  exact_mod_cast hdim.symm


private theorem filtrationHilbertFunction (F : GradedPrimeFiltration G U)
    (h₀ : Connected k G) (hstd : Specs.P103.Graded.standardValue G)
    (hG : ∀ j, G.piece j = (polynomialPiece k n j).toAddSubgroup) (j : ℤ) :
    fieldHilbertFunction k G U h₀ j =
      ∑ i : Fin F.length, standardFieldHilbertFunction (F.prime i).asIdeal (j - F.shift i) := by
  let h (i : Fin (F.length + 1)) := fieldHilbertFunction k G (stageGrading F i) h₀ j
  have hfirst : h 0 = 0 := by
    let : Subsingleton (F.stage 0) := by
      rw [F.first_eq_bot]
      infer_instance
    have hzero : Module.finrank k (fieldComponent k G (stageGrading F 0) h₀ j) = 0 :=
      Module.finrank_zero_of_subsingleton
    simp [h, fieldHilbertFunction, hzero]
  have hlast : h (Fin.last F.length) = fieldHilbertFunction k G U h₀ j := by
    let A := fieldComponent k G (stageGrading F (Fin.last F.length)) h₀ j
    let B := fieldComponent k G U h₀ j
    let f : A →ₗ[k] B :=
      (((F.stage (Fin.last F.length)).subtype.restrictScalars k).domRestrict A).codRestrict B
        (fun x => x.2)
    have hf : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun z : B => (z : M)) hxy
      · intro x
        have hx : (x : M) ∈ F.stage (Fin.last F.length) := by
          rw [F.last_eq_top]
          trivial
        exact ⟨⟨⟨x, hx⟩, x.2⟩, rfl⟩
    exact congrArg Int.ofNat (LinearEquiv.ofBijective f hf).finrank_eq
  have hstep (i : Fin F.length) :
      standardFieldHilbertFunction (F.prime i).asIdeal (j - F.shift i) =
        h i.succ - h i.castSucc := by
    have hi := filtrationStepHilbertFunction F h₀ hstd hG i j
    change h i.succ = h i.castSucc + _ at hi
    omega
  simp_rw [hstep]
  rw [Finset.sum_sub_distrib]
  have h₁ := Fin.sum_univ_succ h
  have h₂ := Fin.sum_univ_castSucc h
  rw [← hlast]
  omega

end Filtration

private theorem primeHilbertPolynomial {k : Type*} [Field k] {n : ℕ}
    {G : NonnegativeGrading (Specs.JointGeometry.GEO02.ModuleDefs.Polynomial k n)}
    (h₀ : Connected k G) (hstd : Specs.P103.Graded.standardValue G)
    (hG : ∀ j, G.piece j = (polynomialPiece k n j).toAddSubgroup)
    (q : PrimeSpectrum (Specs.JointGeometry.GEO02.ModuleDefs.Polynomial k n))
    (hq : q.asIdeal.IsHomogeneous G.piece) :
    ∃ (d : ℕ) (P : Polynomial ℚ),
      ringKrullDim (_ ⧸ q.asIdeal) = (d : WithBot ℕ∞) ∧
      EventuallyPolynomial (standardFieldHilbertFunction q.asIdeal) P ∧
      (d = 0 → P = 0) ∧
      (0 < d → P ≠ 0 ∧ P.natDegree = d - 1 ∧
        ∃ e : ℕ, 0 < e ∧ multiplicityAt d P = (e : ℚ)) := by
  let R := Specs.JointGeometry.GEO02.ModuleDefs.Polynomial k n
  let U : ModuleGrading G R :=
    { piece := G.piece
      decomposition := G.grading.toDecomposition
      compatible := ⟨fun _ _ _ _ ha hb => SetLike.mul_mem_graded ha hb⟩ }
  let V := quotientGrading G U (q.asIdeal : Submodule R R) (fun j x hx => hq j hx)
  have hfn : fieldHilbertFunction k G V h₀ = standardFieldHilbertFunction q.asIdeal := by
    funext j
    have hpiece : fieldComponent k G V h₀ j = idealQuotientPiece q.asIdeal j := by
      ext z
      change (∃ a ∈ G.piece j, (q.asIdeal : Submodule R R).mkQ a = z) ↔ _
      rw [hG]
      rfl
    unfold fieldHilbertFunction standardFieldHilbertFunction
    rw [hpiece]
  obtain ⟨d, P, hdim, he, hz, hp⟩ := gradedHilbertPolynomial G V h₀ hstd
  rw [Module.supportDim_quotient_eq_ringKrullDim] at hdim
  exact ⟨d, P, hdim, hfn ▸ he, hz, hp⟩


private theorem multiplicityAt_shift {d : ℕ} {P : Polynomial ℚ}
    (hP : P.natDegree ≤ d - 1) (b : ℤ) :
    multiplicityAt d (P.comp (Polynomial.X - Polynomial.C (b : ℚ))) =
      multiplicityAt d P := by
  let L := Polynomial.X - Polynomial.C (b : ℚ)
  have hL : L.natDegree = 1 := Polynomial.natDegree_X_sub_C _
  have hc : (P.comp L).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, hL, mul_one]
  change ((d - 1).factorial : ℚ) * (P.comp L).coeff (d - 1) =
    ((d - 1).factorial : ℚ) * P.coeff (d - 1)
  congr 1
  rcases hP.eq_or_lt with he | hl
  · calc
      (P.comp L).coeff (d - 1) = (P.comp L).leadingCoeff := by
        rw [Polynomial.leadingCoeff, hc, he]
      _ = P.leadingCoeff := by
        rw [Polynomial.leadingCoeff_comp (by simp [hL]),
          (Polynomial.monic_X_sub_C (b : ℚ)).leadingCoeff, one_pow, mul_one]
      _ = P.coeff (d - 1) := by rw [Polynomial.leadingCoeff, he]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hc ▸ hl),
      Polynomial.coeff_eq_zero_of_natDegree_lt hl]

open scoped Classical in
private theorem localLength_eq_fiber_card {k : Type*} [Field k] {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module (Specs.JointGeometry.GEO02.ModuleDefs.Polynomial k n) M]
    [Module.Finite (Specs.JointGeometry.GEO02.ModuleDefs.Polynomial k n) M]
    {G : NonnegativeGrading (Specs.JointGeometry.GEO02.ModuleDefs.Polynomial k n)}
    {U : ModuleGrading G M} (F : GradedPrimeFiltration G U)
    (q : PrimeSpectrum (Specs.JointGeometry.GEO02.ModuleDefs.Polynomial k n))
    (hq : q ∈ Module.support _ M)
    (hd : ringKrullDim (_ ⧸ q.asIdeal) =
      Module.supportDim (Specs.JointGeometry.GEO02.ModuleDefs.Polynomial k n) M) :
    localLength (M := M) q =
      ((Finset.univ.filter fun i => F.prime i = q).card : ℕ∞) := by
  classical
  rw [Filtration.localLength_eq_count G U F q hq hd, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => by split <;> simp_all)

theorem hilbertMultiplicity : Specs.JointGeometry.GEO02.Multiplicity.hilbertMultiplicityType := by
  intro k _ n M _ _ _ _ _ G U h₀ hG d hd hdim
  classical
  let R := Specs.JointGeometry.GEO02.ModuleDefs.Polynomial k n
  have hG' : G = GradedPieces.polynomialGrading k n := grading_eq_of_piece_eq (funext hG)
  have hstd : Specs.P103.Graded.standardValue G :=
    hG' ▸ GradedPieces.polynomialGrading_standard k n
  let : Nontrivial M := (Module.supportDim_ne_bot_iff_nontrivial R M).mp (by
    rw [show Module.supportDim R M = (d : WithBot ℕ∞) from hdim, ← WithBot.coe_natCast]
    exact WithBot.coe_ne_bot)
  obtain ⟨m, P, hM, hP, _, hPm⟩ := gradedHilbertPolynomial G U h₀ hstd
  have hmd : m = d := by exact_mod_cast (hM.symm.trans hdim)
  subst m
  obtain ⟨hPne, hPdeg, e, he, hPe⟩ := hPm hd
  obtain ⟨F⟩ := Filtration.existsFiltration G U
  have hAll (q : PrimeSpectrum R) : ∃ (m : ℕ) (Q : Polynomial ℚ),
      q.asIdeal.IsHomogeneous G.piece →
      ringKrullDim (R ⧸ q.asIdeal) = (m : WithBot ℕ∞) ∧
      EventuallyPolynomial (standardFieldHilbertFunction q.asIdeal) Q ∧
      (m = 0 → Q = 0) ∧
      (0 < m → Q ≠ 0 ∧ Q.natDegree = m - 1 ∧
        ∃ a : ℕ, 0 < a ∧ multiplicityAt m Q = (a : ℚ)) := by
    by_cases hq : q.asIdeal.IsHomogeneous G.piece
    · obtain ⟨m, Q, hh⟩ := primeHilbertPolynomial h₀ hstd hG q hq
      exact ⟨m, Q, fun _ => hh⟩
    · exact ⟨0, 0, fun h => (hq h).elim⟩
  choose D Q hQ using hAll
  let T : Finset (PrimeSpectrum R) :=
    (Finset.univ.filter fun i => D (F.prime i) = d).image F.prime
  have hprimeSupport (i : Fin F.length) : F.prime i ∈ Module.support R M := by
    rw [F.toPrimeFiltration.support_eq]
    exact Set.mem_iUnion.mpr ⟨i, (PrimeSpectrum.mem_zeroLocus _ _).mpr le_rfl⟩
  have hprimeDim (i : Fin F.length) :
      ringKrullDim (R ⧸ (F.prime i).asIdeal) = (D (F.prime i) : WithBot ℕ∞) :=
    (hQ _ (F.prime_homogeneous i)).1
  have hmax (i : Fin F.length) : D (F.prime i) ≤ d := by
    have hle : ringKrullDim (R ⧸ (F.prime i).asIdeal) ≤ Module.supportDim R M := by
      rw [F.toPrimeFiltration.supportDim_eq]
      exact le_iSup (fun i => ringKrullDim (R ⧸ (F.prime i).asIdeal)) i
    rw [hprimeDim, hdim] at hle
    exact_mod_cast hle
  have hT (q : PrimeSpectrum R) : q ∈ T ↔
      q ∈ Module.support R M ∧ ringKrullDim (R ⧸ q.asIdeal) = (d : WithBot ℕ∞) := by
    constructor
    · intro hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨hprimeSupport i, (hprimeDim i).trans (by rw [(Finset.mem_filter.mp hi).2])⟩
    · rintro ⟨hq, hqd⟩
      have hc := localLength_eq_fiber_card F q hq (hqd.trans hdim.symm)
      have hpos : 0 < localLength (M := M) q := by
        have : Nontrivial (LocalizedModule q.asIdeal.primeCompl M) := Module.mem_support_iff.mp hq
        let : Module (Localization.AtPrime q.asIdeal) (LocalizedModule q.asIdeal.primeCompl M) :=
          IsLocalizedModule.module q.asIdeal.primeCompl
            (LocalizedModule.mkLinearMap q.asIdeal.primeCompl M)
        exact Module.length_pos
      rw [hc] at hpos
      have hn : 0 < (Finset.univ.filter fun i => F.prime i = q).card := by exact_mod_cast hpos
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hn
      have hiq := (Finset.mem_filter.mp hi).2
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hiq⟩
      rw [← hiq, hprimeDim] at hqd
      exact_mod_cast hqd
  have hCount (q : PrimeSpectrum R) (hq : q ∈ T) :
      localLength (M := M) q =
        ((Finset.univ.filter fun i => F.prime i = q).card : ℕ∞) := by
    obtain ⟨hs, hdq⟩ := (hT q).mp hq
    exact localLength_eq_fiber_card F q hs (hdq.trans hdim.symm)
  refine ⟨P, e, T, Q, hP, hPne, hPdeg, he, hPe, hT, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    have hi' := (Finset.mem_filter.mp hi).2
    obtain ⟨_, hpol, _, hpos⟩ := hQ _ (F.prime_homogeneous i)
    rw [hi'] at hpos
    refine ⟨F.prime_homogeneous i, ?_, hpol, (hpos hd).2.2⟩
    rw [hCount _ hq]
    simp
  · let shiftPoly (i : Fin F.length) :=
      (Q (F.prime i)).comp (Polynomial.X - Polynomial.C (F.shift i : ℚ))
    have hsum : EventuallyPolynomial (fieldHilbertFunction k G U h₀)
        (∑ i : Fin F.length, shiftPoly i) := by
      have hsh (i : Fin F.length) : EventuallyPolynomial
          (fun j => standardFieldHilbertFunction (F.prime i).asIdeal (j - F.shift i))
          (shiftPoly i) := by
        obtain ⟨A, hA⟩ := (hQ _ (F.prime_homogeneous i)).2.1
        refine ⟨A + F.shift i, fun j hj => ?_⟩
        simpa [shiftPoly, Polynomial.eval_comp] using hA (j - F.shift i) (by omega)
      have ha (i : Fin F.length) : ∀ᶠ j : ℤ in Filter.atTop,
          (standardFieldHilbertFunction (F.prime i).asIdeal (j - F.shift i) : ℚ) =
            (shiftPoly i).eval (j : ℚ) :=
        Filter.eventually_atTop.mpr (hsh i)
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr ha)
      refine ⟨J, fun j hj => ?_⟩
      rw [filtrationHilbertFunction F h₀ hstd hG, Int.cast_sum, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ => hJ j hj i
    have hPsum := eventuallyPolynomial_unique hP hsum
    have hterm (i : Fin F.length) : multiplicityAt d (shiftPoly i) =
        if F.prime i ∈ T then multiplicityAt d (Q (F.prime i)) else 0 := by
      obtain ⟨_, _, hzero, hpos⟩ := hQ _ (F.prime_homogeneous i)
      by_cases hi : D (F.prime i) = d
      · have hit := (hT _).mpr ⟨hprimeSupport i, (hprimeDim i).trans (by rw [hi])⟩
        rw [ite_eq_left hit]
        apply multiplicityAt_shift
        exact ((hpos (hi.symm ▸ hd)).2.1.trans (by rw [hi])).le
      · have hit : F.prime i ∉ T := by
          intro ht
          have h := ((hT _).mp ht).2
          rw [hprimeDim] at h
          exact hi (by exact_mod_cast h)
        rw [ite_eq_right hit]
        by_cases hz : D (F.prime i) = 0
        · simp [shiftPoly, hzero hz, multiplicityAt,
            Specs.JointGeometry.GEO02.Multiplicity.multiplicityAt]
        · have hdeg := (hpos (Nat.pos_of_ne_zero hz)).2.1
          have hdeg' : (shiftPoly i).natDegree < d - 1 := by
            dsimp only [shiftPoly]
            rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one, hdeg]
            have hle := hmax i
            omega
          simp [multiplicityAt, Specs.JointGeometry.GEO02.Multiplicity.multiplicityAt,
            Polynomial.coeff_eq_zero_of_natDegree_lt hdeg']
    calc
      multiplicityAt d P = ∑ i : Fin F.length, multiplicityAt d (shiftPoly i) := by
        rw [hPsum]
        simp only [multiplicityAt, Specs.JointGeometry.GEO02.Multiplicity.multiplicityAt,
          Polynomial.finsetSum_coeff, Finset.mul_sum]
      _ = ∑ i ∈ Finset.univ with F.prime i ∈ T, multiplicityAt d (Q (F.prime i)) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun i _ => hterm i)
      _ = ∑ q ∈ T, ((localLength (M := M) q).toNat : ℚ) * multiplicityAt d (Q q) := by
        rw [← Finset.sum_fiberwise_eq_sum_filter' Finset.univ T F.prime
          (fun q => multiplicityAt d (Q q))]
        exact Finset.sum_congr rfl (fun q hq => by rw [hCount q hq]; simp [Finset.sum_const])

end

end JointGeometry.GEO02.Multiplicity
