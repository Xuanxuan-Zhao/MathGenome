import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Parameters
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_CM
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Dimension
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Filtration
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

open MvPolynomial RingTheory.Sequence
open scoped Pointwise

namespace JointGeometry.GEO02_D03_A02_Parameters

noncomputable section

universe u
variable {K : Type u} [Field K] {m : ℕ}

private abbrev Forms (K : Type u) [Field K] (m : ℕ) :=
  homogeneousSubmodule (Fin m) K 1

private theorem map_component {m l : ℕ}
    (f : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin l) K)
    (hf : ∀ p j, p.IsHomogeneous j → (f p).IsHomogeneous j) (j : ℕ)
    (p : MvPolynomial (Fin m) K) :
    f (homogeneousComponent j p) = homogeneousComponent j (f p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    have ha := isHomogeneous_monomial (σ := Fin m) c (n := a.degree) rfl
    rw [homogeneousComponent_of_mem ha, homogeneousComponent_of_mem (hf _ _ ha)]
    split_ifs <;> simp
  | add p q hp hq => simp [hp, hq]

private def formsMap {l : ℕ}
    (f : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin l) K)
    (hf : ∀ p j, p.IsHomogeneous j → (f p).IsHomogeneous j) :
    Forms K m →ₗ[K] Forms K l :=
  (f.toLinearMap.comp (Forms K m).subtype).codRestrict _ fun x => hf _ _ x.2

private theorem formsMap_surjective {l : ℕ}
    (f : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin l) K)
    (hf : ∀ p j, p.IsHomogeneous j → (f p).IsHomogeneous j)
    (hs : Function.Surjective f) : Function.Surjective (formsMap f hf) := by
  intro x
  obtain ⟨p, hp⟩ := hs x
  refine ⟨⟨_, homogeneousComponent_mem 1 p⟩, Subtype.ext ?_⟩
  change f (homogeneousComponent 1 p) = x.val
  rw [map_component f hf, hp, homogeneousComponent_eq_self x.2]

private def variablesBasis (K : Type u) [Field K] (l : ℕ) :
    Module.Basis (Fin l) K (Forms K l) :=
  (Module.Basis.span (linearIndependent_X (R := K) (σ := Fin l))).map
    (LinearEquiv.ofEq _ _ homogeneousSubmodule_one_eq_span_X.symm)

@[simp] private theorem variablesBasis_apply (K : Type u) [Field K] (l : ℕ) (i : Fin l) :
    ((variablesBasis K l i : Forms K l) : MvPolynomial (Fin l) K) = X i := by
  simp [variablesBasis, Module.Basis.span_apply]

private theorem lineCoordinates (a : Fin 2 → Forms K 2) (ha : LinearIndependent K a) :
    ∃ e : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
      ∀ i, e (X i) = (a i).val := by
  let b := basisOfLinearIndependentOfCardEqFinrank ha
    ((Module.finrank_eq_card_basis (variablesBasis K 2)).symm)
  let c := variablesBasis K 2
  let e := (SymmetricAlgebra.equivMvPolynomial b).symm.trans
    (SymmetricAlgebra.equivMvPolynomial c)
  refine ⟨e, fun i => ?_⟩
  have hc : c.constr K X = (Forms K 2).subtype := by
    apply c.ext
    intro j
    rw [Module.Basis.constr_basis]
    exact (variablesBasis_apply K 2 j).symm
  simp [e, SymmetricAlgebra.equivMvPolynomial, hc, b]

private theorem height_of_all_variables
    (p : Ideal (MvPolynomial (Fin m) K)) [p.IsPrime]
    (hp : ∀ i : Fin m, X i ∈ p) : p.height = (m : ℕ∞) := by
  let A := MvPolynomial (Fin m) K ⧸ p
  let z : MvPolynomial (Fin m) K →ₐ[K] K := aeval fun _ => 0
  have hz : Ideal.Quotient.mkₐ K p = (Algebra.ofId K A).comp z := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [z, Ideal.Quotient.eq_zero_iff_mem, hp i]
  have hs : Function.Surjective (algebraMap K A) := by
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨z f, (congrArg (fun h : MvPolynomial (Fin m) K →ₐ[K] A => h f) hz).symm⟩
  have hd : ringKrullDim A = 0 :=
    le_antisymm ((ringKrullDim_le_of_surjective (algebraMap K A) hs).trans_eq
      (ringKrullDim_eq_zero_of_field K)) ringKrullDim_nonneg_of_nontrivial
  have h := JointGeometry.GEO02_D03_A02_Dimension.polynomialPrimeDimension K (Fin m) p
  change (p.height : WithBot ℕ∞) + ringKrullDim A = _ at h
  rw [hd, add_zero, Nat.card_fin] at h
  exact WithBot.coe_inj.mp h

private theorem append_linear_regular (g : List (MvPolynomial (Fin m) K))
    (hg : IsRegular (MvPolynomial (Fin m) K) g)
    (x : MvPolynomial (Fin m) K) (hx : x.IsHomogeneous 1)
    (hreg : IsSMulRegular (MvPolynomial (Fin m) K ⧸ Ideal.ofList g) x)
    (hpos : ∀ f ∈ g, constantCoeff f = 0) :
    IsRegular (MvPolynomial (Fin m) K) (g ++ [x]) := by
  refine ⟨?_, ?_⟩
  · rw [isWeaklyRegular_append_iff]
    refine ⟨hg.toIsWeaklyRegular, ?_⟩
    rw [isWeaklyRegular_singleton_iff, Ideal.smul_eq_mul, Ideal.mul_top]
    exact hreg
  · rw [Ideal.smul_eq_mul, Ideal.mul_top]
    have hproper : Ideal.ofList (g ++ [x]) ≤ RingHom.ker
        (constantCoeff : MvPolynomial (Fin m) K →+* K) := by
      apply Ideal.span_le.mpr
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hpos f hf
      · simp only [List.mem_singleton] at hf
        subst f
        exact hx.coeff_eq_zero (by simp)
    exact ne_of_gt (lt_of_le_of_lt hproper ((RingHom.ker_ne_top _).lt_top))

private theorem chooseLinear [Infinite K] (g : List (MvPolynomial (Fin m) K))
    (hg : IsRegular (MvPolynomial (Fin m) K) g) (hlen : g.length < m)
    (B : Submodule K (Forms K m)) (hB : B ≠ ⊤) :
    ∃ x : Forms K m, x ∉ B ∧ IsSMulRegular (MvPolynomial (Fin m) K ⧸ Ideal.ofList g) x.val := by
  classical
  let S := MvPolynomial (Fin m) K
  let P := {p : Ideal S // p ∈ associatedPrimes S (S ⧸ Ideal.ofList g)}
  let _ : Fintype P := (associatedPrimes.finite S (S ⧸ Ideal.ofList g)).fintype
  let C : Option P → Submodule K (Forms K m) := fun i => i.elim B fun p =>
    (p.val.restrictScalars K).comap (Forms K m).subtype
  have hC : ∀ i, C i ≠ ⊤ := by
    intro i
    cases i with
    | none => exact hB
    | some p =>
      let _ : p.val.IsPrime := p.property.isPrime
      intro h
      have hvars (j : Fin m) : X j ∈ p.val := by
        have hx : (⟨X j, isHomogeneous_X K j⟩ : Forms K m) ∈ C (some p) :=
          h.symm ▸ Submodule.mem_top
        exact hx
      have hp := (JointGeometry.regularCutAssociatedHeight
        (JointGeometry.polynomialCohenMacaulay K m) g hg p.val p.property).2
      rw [height_of_all_variables p.val hvars] at hp
      exact (Nat.ne_of_gt hlen) (ENat.natCast_inj.mp hp)
  have h := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt
    (Finset.univ : Finset (Option P)) C hC (by simp [ENat.card_eq_top_of_infinite])
  obtain ⟨x, -, hx⟩ := Set.exists_of_ssubset h
  simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, SetLike.mem_coe,
    not_exists] at hx
  refine ⟨x, hx none, ?_⟩
  change x.val ∈ {r : S | IsSMulRegular (S ⧸ Ideal.ofList g) r}
  apply Set.notMem_compl_iff.mp
  change x.val ∉ {r : S | IsSMulRegular (S ⧸ Ideal.ofList g) r}ᶜ
  rw [← biUnion_associatedPrimes_eq_compl_regular]
  simp only [Set.mem_iUnion, not_exists]
  intro p hp hm
  exact hx (some ⟨p, hp⟩) hm


private theorem positive_constant {p : MvPolynomial (Fin m) K} {d : ℕ} (hd : 0 < d)
    (hp : p.IsHomogeneous d) : constantCoeff p = 0 :=
  hp.coeff_eq_zero (by simpa using hd.ne)

private theorem chooseParameters [Infinite K]
    (g : List (MvPolynomial (Fin m) K)) (hg : IsRegular (MvPolynomial (Fin m) K) g)
    (hlen : g.length + 2 = m) (hpos : ∀ f ∈ g, constantCoeff f = 0)
    (line : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin 2) K)
    (hs : Function.Surjective line)
    (hl : ∀ (f : MvPolynomial (Fin m) K) j, f.IsHomogeneous j → (line f).IsHomogeneous j) :
    ∃ w : Fin 2 → MvPolynomial (Fin m) K,
      (∀ i, (w i).IsHomogeneous 1) ∧
      (∃ e : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K,
        ∀ i, e (X i) = line (w i)) ∧
      IsRegular (MvPolynomial (Fin m) K) (g ++ [w 0, w 1]) := by
  let F := formsMap line hl
  have hF := formsMap_surjective line hl hs
  have hproper (B : Submodule K (Forms K 2)) (hB : B ≠ ⊤) : B.comap F ≠ ⊤ := by
    intro h
    apply hB
    rw [← Submodule.map_comap_eq_of_surjective hF B, h, Submodule.map_top,
      LinearMap.range_eq_top.mpr hF]
  obtain ⟨x, hx, hxreg⟩ := chooseLinear g hg (by omega) ((⊥ : Submodule K (Forms K 2)).comap F)
    (hproper _ (by
      intro h
      have hm : variablesBasis K 2 0 ∈ (⊥ : Submodule K (Forms K 2)) :=
        h.symm ▸ Submodule.mem_top
      exact (variablesBasis K 2).ne_zero 0 (by simpa using hm)))
  have hx' : F x ≠ 0 := hx
  have hgx := append_linear_regular g hg x.val x.2 hxreg hpos
  have hlenx : (g ++ [x.val]).length < m := by simp; omega
  have hproper' : Submodule.span K {F x} ≠ ⊤ := by
    intro he
    have hr := finrank_span_singleton (K := K) hx'
    rw [he, finrank_top, Module.finrank_eq_card_basis (variablesBasis K 2)] at hr
    simp at hr
  obtain ⟨y, hy, hyreg⟩ := chooseLinear (g ++ [x.val]) hgx hlenx
    ((Submodule.span K {F x}).comap F) (hproper _ hproper')
  let w : Fin 2 → Forms K m := ![x, y]
  have hxy : LinearIndependent K (fun i => F (w i)) := by
    rw [linearIndependent_fin2]
    change F y ≠ 0 ∧ ∀ a : K, a • F y ≠ F x
    refine ⟨fun h => hy (show F y ∈ Submodule.span K {F x} by simp [h]), ?_⟩
    intro a ha
    have ha' : a ≠ 0 := by
      intro hh
      subst a
      exact hx' (by simpa using ha.symm)
    apply hy
    change F y ∈ Submodule.span K {F x}
    rw [Submodule.mem_span_singleton]
    exact ⟨a⁻¹, by rw [← ha, smul_smul, inv_mul_cancel₀ ha', one_smul]⟩
  refine ⟨fun i => (w i).val, fun i => (w i).2, lineCoordinates _ hxy, ?_⟩
  change IsRegular _ (g ++ [x.val, y.val])
  rw [← show (g ++ [x.val]) ++ [y.val] = g ++ [x.val, y.val] by simp]
  apply append_linear_regular _ hgx _ y.2 hyreg
  intro f hf
  rcases List.mem_append.mp hf with h | h
  · exact hpos _ h
  · simp only [List.mem_singleton] at h
    subst f
    exact positive_constant Nat.one_pos x.2

private theorem zeroDimensional (g : List (MvPolynomial (Fin m) K))
    (hg : IsRegular (MvPolynomial (Fin m) K) g) (hlen : g.length = m) :
    ringKrullDim (MvPolynomial (Fin m) K ⧸ Ideal.ofList g) = 0 := by
  let S := MvPolynomial (Fin m) K
  let I := Ideal.ofList g
  have ht : I ≠ ⊤ := by
    have h := hg.top_ne_smul
    change (⊤ : Ideal S) ≠ I • ⊤ at h
    rw [Ideal.smul_eq_mul, Ideal.mul_top] at h
    exact h.symm
  let _ : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr ht
  refine le_antisymm ((show ringKrullDim (S ⧸ I) ≤ 0 from ?_)) ringKrullDim_nonneg_of_nontrivial
  apply (Ring.krullDimLE_iff (n := 0)).mp
  refine Ring.KrullDimLE.mk₀ fun q hq => ?_
  let f := Ideal.Quotient.mk I
  let p := q.comap f
  let _ : p.IsPrime := hq.comap f
  have hI : I ≤ p := by
    intro x hx
    change f x ∈ q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact q.zero_mem
  have hp := Ideal.height_mono hI
  rw [JointGeometry.regularSequenceHeight (JointGeometry.polynomialCohenMacaulay K m) g hg,
    hlen] at hp
  have hdim : ringKrullDim S = (m : WithBot ℕ∞) := by
    simp [S, ringKrullDim_eq_zero_of_field]
  let _ : FiniteRingKrullDim S := finiteRingKrullDim_iff_ne_bot_and_top.mpr (by rw [hdim]; exact ⟨WithBot.coe_ne_bot, fun h => ENat.natCast_ne_top m (WithBot.coe_inj.mp h)⟩)
  have hmax : p.IsMaximal := Ideal.isMaximal_of_height_eq_ringKrullDim (by
    rw [hdim]
    exact le_antisymm (hdim ▸ Ideal.height_le_ringKrullDim_of_isPrime)
      (WithBot.coe_le_coe.mpr hp))
  have hm := Ideal.map_eq_top_or_isMaximal_of_surjective f Ideal.Quotient.mk_surjective hmax
  rw [Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective] at hm
  exact hm.resolve_left hq.ne_top

private abbrev Binary (K : Type u) [Field K] := MvPolynomial (Fin 2) K

private theorem binary_augmentation :
    (idealOfVars (Fin 2) K : Ideal (Binary K)) =
      Ideal.span ({X 0} : Set (Binary K)) ⊔ Ideal.span {X 1} := by
  rw [← Ideal.span_insert]
  change Ideal.span (Set.range (X : Fin 2 → Binary K)) = _
  apply congrArg Ideal.span
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private theorem decompose_augmentation (p : Binary K) (hp : constantCoeff p = 0) :
    ∃ a b : Binary K, p = X 0 * a + X 1 * b := by
  have h : p ∈ idealOfVars (Fin 2) K := by
    rw [← pow_one (idealOfVars (Fin 2) K), mem_pow_idealOfVars_iff']
    intro d hd
    have hz : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    simpa [hz, ← constantCoeff_eq] using hp
  rw [binary_augmentation] at h
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
  obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨b', rfl⟩ := Ideal.mem_span_singleton'.mp hb
  exact ⟨a', b', by simpa only [mul_comm a', mul_comm b'] using hab.symm⟩

/-- Lifts of a basis modulo a regular pair are independent once they generate.
The augmentation ideal separates the finite free module of coefficient vectors. -/
private theorem independent_lifts {T Q : Type u} [CommRing T] [CommRing Q]
    [Algebra K T] [Algebra K Q] (w : Fin 2 → T) (q : T →ₐ[K] Q)
    (hq : ∀ i, q (w i) = 0)
    (hu : IsSMulRegular T (w 0))
    (hv : IsSMulRegular (T ⧸ Ideal.span {w 0}) (w 1))
    {r : ℕ} (b : Fin r → T) (hb : LinearIndependent K (q ∘ b)) :
    let R := Binary K
    let param : R →ₐ[K] T := aeval w
    letI : Algebra R T := param.toRingHom.toAlgebra
    Function.Surjective (Fintype.linearCombination R b) →
      Function.Injective (Fintype.linearCombination R b) := by
  classical
  dsimp only
  let R := Binary K
  let param : R →ₐ[K] T := aeval w
  let _ : Algebra R T := param.toRingHom.toAlgebra
  let F : (Fin r → R) →ₗ[R] T := Fintype.linearCombination R b
  intro hF
  have hF' : Function.Surjective F := hF
  have hqparam : q.comp param = aeval (fun _ : Fin 2 => (0 : Q)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [param, hq]
  have hscalar (p : R) : q (param p) = algebraMap K Q (constantCoeff p) := by
    change (q.comp param) p = _
    rw [hqparam, aeval_zero']
  have hsum (a : Fin r → R) : F a = ∑ i, param (a i) * b i := by
    simp only [F, Fintype.linearCombination_apply]
    rfl
  have hconstant (a : Fin r → R) (ha : F a = 0) (i : Fin r) :
      constantCoeff (a i) = 0 := by
    have h := congrArg q ha
    rw [hsum, map_sum, map_zero] at h
    simp only [map_mul, hscalar, ← Algebra.smul_def] at h
    exact (Fintype.linearIndependent_iff.mp hb (fun i => constantCoeff (a i)) h) i
  have hpx (i : Fin 2) (t : T) : (X i : R) • t = w i * t := by
    change param (X i) * t = _
    rw [show param (X i) = w i from aeval_X _ _]
  have hstep (a : Fin r → R) (ha : F a = 0) :
      ∃ s t : Fin r → R, F s = 0 ∧ F t = 0 ∧ a = (X 0 : R) • s + (X 1 : R) • t := by
    choose s t hst using fun i => decompose_augmentation (a i) (hconstant a ha i)
    have hdecomp : a = (X 0 : R) • s + (X 1 : R) • t := funext hst
    have hrel : w 0 * F s + w 1 * F t = 0 := by
      rw [hdecomp, map_add, map_smul, map_smul] at ha
      simpa only [hpx] using ha
    let I : Ideal T := Ideal.span {w 0}
    let π := Ideal.Quotient.mk I
    have hz : π (w 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have ht : π (F t) = 0 := hv.right_eq_zero_of_smul (by
      change π (w 1) * π (F t) = 0
      simpa only [map_add, map_mul, hz, zero_mul, zero_add, map_zero] using congrArg π hrel)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp ht)
    have hs : F s + w 1 * c = 0 := hu.right_eq_zero_of_smul (by
      rw [smul_eq_mul, mul_add]
      linear_combination hrel + w 1 * hc)
    obtain ⟨d, hd⟩ := hF' c
    refine ⟨s + (X 1 : R) • d, t - (X 0 : R) • d, ?_, ?_, ?_⟩
    · simpa only [map_add, map_smul, hpx, hd] using hs
    · rw [map_sub, map_smul, hpx, hd, ← hc, mul_comm, sub_self]
    · rw [hdecomp]
      apply funext
      intro i
      change X 0 * s i + X 1 * t i =
        X 0 * (s i + X 1 * d i) + X 1 * (t i - X 0 * d i)
      ring
  let I : Ideal R := idealOfVars (Fin 2) K
  have hi0 : (X (R := K) (0 : Fin 2)) ∈ I := Ideal.subset_span ⟨0, rfl⟩
  have hi1 : (X (R := K) (1 : Fin 2)) ∈ I := Ideal.subset_span ⟨1, rfl⟩
  have hpow (j : ℕ) (a : Fin r → R) (ha : F a = 0) (i : Fin r) : a i ∈ I ^ j := by
    induction j generalizing a with
    | zero => simp
    | succ j ih =>
      obtain ⟨s, t, hs, ht, rfl⟩ := hstep a ha
      rw [pow_succ']
      exact Ideal.add_mem _ (Ideal.mul_mem_mul hi0 (ih s hs))
        (Ideal.mul_mem_mul hi1 (ih t ht))
  have hI : I ≠ ⊤ := by
    refine ne_top_of_le_ne_top (RingHom.ker_ne_top (constantCoeff : R →+* K)) ?_
    exact Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact constantCoeff_X K i)
  apply (LinearMap.ker_eq_bot (f := F)).mp
  rw [eq_bot_iff]
  intro a ha
  change F a = 0 at ha
  apply (Submodule.mem_bot R).mpr
  apply funext
  intro i
  have hh : a i ∈ ⨅ j : ℕ, I ^ j := Ideal.mem_iInf.mpr fun j => hpow j a ha i
  rwa [Ideal.iInf_pow_eq_bot_of_isDomain I hI, Ideal.mem_bot] at hh

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem homogeneous_ofList (g : List (MvPolynomial (Fin m) K))
    (hg : ∀ p ∈ g, ∃ j, p.IsHomogeneous j) :
    (Ideal.ofList g).IsHomogeneous (homogeneousSubmodule (Fin m) K) := by
  apply Ideal.homogeneous_span
  exact hg

private theorem component_linear_mul (j : ℕ) (x p : MvPolynomial (Fin m) K)
    (hx : x.IsHomogeneous 1) :
    homogeneousComponent j (x * p) =
      if j = 0 then 0 else x * homogeneousComponent (j - 1) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    have ha := isHomogeneous_monomial (σ := Fin m) c (n := a.degree) rfl
    rw [homogeneousComponent_of_mem (hx.mul ha), homogeneousComponent_of_mem ha]
    by_cases h : j = 0
    · simp [h, show 0 ≠ 1 + a.degree by omega]
    · have hh : (j = 1 + a.degree) ↔ (j - 1 = a.degree) := by omega
      simp only [ite_eq_right h, hh]
      split_ifs <;> simp
  | add p q hp hq =>
    rw [mul_add, map_add, hp, hq, map_add]
    split_ifs <;> simp [mul_add]

/-- Any homogeneous basis of the cut by two linear forms has homogeneous lifts
which generate the complete intersection over the parameter algebra. -/
private theorem generate_lifts (g : List (MvPolynomial (Fin m) K))
    (hg : ∀ p ∈ g, ∃ j, p.IsHomogeneous j)
    (w : Fin 2 → MvPolynomial (Fin m) K) (hw : ∀ i, (w i).IsHomogeneous 1)
    {r : ℕ} (p : Fin r → MvPolynomial (Fin m) K)
    (hp : ∀ i, ∃ j, (p i).IsHomogeneous j)
    (b : Module.Basis (Fin r) K (MvPolynomial (Fin m) K ⧸ Ideal.ofList (g ++ [w 0, w 1])))
    (hb : ∀ i, Ideal.Quotient.mk (Ideal.ofList (g ++ [w 0, w 1])) (p i) = b i) :
    let T := MvPolynomial (Fin m) K ⧸ Ideal.ofList g
    let param : Binary K →ₐ[K] T := aeval (fun i => Ideal.Quotient.mk (Ideal.ofList g) (w i))
    letI : Algebra (Binary K) T := param.toRingHom.toAlgebra
    Submodule.span (Binary K) (Set.range (fun i => Ideal.Quotient.mk (Ideal.ofList g) (p i))) =
      (⊤ : Submodule (Binary K) T) := by
  classical
  dsimp only
  let S := MvPolynomial (Fin m) K
  let I := Ideal.ofList g
  let J := Ideal.ofList (g ++ [w 0, w 1])
  let T := S ⧸ I
  let R := Binary K
  let μ := Ideal.Quotient.mk I
  let π := Ideal.Quotient.mk J
  let param : R →ₐ[K] T := aeval (fun i => μ (w i))
  let _ : Algebra R T := param.toRingHom.toAlgebra
  let N : Submodule R T := Submodule.span R (Set.range fun i => μ (p i))
  change N = ⊤
  have hI : I.IsHomogeneous (homogeneousSubmodule (Fin m) K) := homogeneous_ofList g hg
  have hwN (i : Fin 2) (f : S) (hf : μ f ∈ N) : μ (w i * f) ∈ N := by
    have h := N.smul_mem (X (R := K) i) hf
    change param (X i) * μ f ∈ N at h
    rwa [show param (X i) = μ (w i) from aeval_X _ _, ← map_mul] at h
  have hpN (i : Fin r) (j : ℕ) (c : K) :
      μ (homogeneousComponent j (c • p i)) ∈ N := by
    obtain ⟨k, hk⟩ := hp i
    rw [map_smul, homogeneousComponent_of_mem hk]
    split_ifs with h
    · have hh := N.smul_mem (C (σ := Fin 2) c) (Submodule.subset_span ⟨i, rfl⟩)
      change param (C c) * μ (p i) ∈ N at hh
      rw [show param (C c) = algebraMap K T c from aeval_C _ _] at hh
      rw [Algebra.smul_def, map_mul]
      exact hh
    · simp
  have hN (j : ℕ) (f : S) (hf : f.IsHomogeneous j) : μ f ∈ N := by
    induction j using Nat.strong_induction_on generalizing f with
    | h j ih =>
      let c : Fin r → K := b.equivFun (π f)
      let f' : S := ∑ i, c i • p i
      have heq : π f' = π f := by
        change (Ideal.Quotient.mkₐ K J) f' = π f
        simp only [f', map_sum, map_smul]
        change (∑ i, c i • π (p i)) = π f
        simp only [show ∀ i, π (p i) = b i from hb]
        exact b.sum_equivFun _ 
      have hmem : f - f' ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
        rw [map_sub, heq, sub_self])
      change f - f' ∈ Ideal.ofList (g ++ [w 0, w 1]) at hmem
      rw [Ideal.ofList_append, Ideal.ofList_cons, Ideal.ofList_singleton] at hmem
      obtain ⟨z, hz, l, hl, hzl⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨a, ha, b', hb', hab⟩ := Submodule.mem_sup.mp hl
      obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton'.mp ha
      obtain ⟨b'', rfl⟩ := Ideal.mem_span_singleton'.mp hb'
      have hf' : f = f' + z + w 0 * a' + w 1 * b'' := by
        rw [← hab] at hzl
        linear_combination -hzl
      have hproj := congrArg (homogeneousComponent j) hf'
      simp only [homogeneousComponent_eq_self hf, map_add] at hproj
      have hz0 : μ (homogeneousComponent j z) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_of_mem hI hz j)
      have hf'N : μ (homogeneousComponent j f') ∈ N := by
        simp only [f', map_sum]
        exact N.sum_mem fun i _ => hpN i j (c i)
      rw [hproj, map_add, map_add, map_add, hz0, add_zero]
      refine N.add_mem (N.add_mem hf'N ?_) ?_
      all_goals
        rw [component_linear_mul _ _ _ (hw _)]
        split_ifs with h
        · simp
        · apply hwN
          exact ih (j - 1) (by omega) _ (homogeneousComponent_isHomogeneous _ _)
  apply top_unique
  intro y _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  change μ f ∈ N
  rw [← sum_homogeneousComponent f, map_sum]
  exact N.sum_mem fun j _ => hN j _ (homogeneousComponent_isHomogeneous _ _)

private theorem regular_pair_quotient (g : List (MvPolynomial (Fin m) K))
    (w : Fin 2 → MvPolynomial (Fin m) K)
    (h : IsRegular (MvPolynomial (Fin m) K) (g ++ [w 0, w 1])) :
    let T := MvPolynomial (Fin m) K ⧸ Ideal.ofList g
    let x := Ideal.Quotient.mk (Ideal.ofList g) (w 0)
    let y := Ideal.Quotient.mk (Ideal.ofList g) (w 1)
    IsSMulRegular T x ∧ IsSMulRegular (T ⧸ Ideal.span {x}) y := by
  let S := MvPolynomial (Fin m) K
  let T := S ⧸ Ideal.ofList g
  have hs := ((isWeaklyRegular_append_iff _ g [w 0, w 1]).mp h.toIsWeaklyRegular).2
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at hs
  have h' := (isWeaklyRegular_map_algebraMap_iff (R := S) T T [w 0, w 1]).mpr hs
  change IsWeaklyRegular T [Ideal.Quotient.mk (Ideal.ofList g) (w 0),
    Ideal.Quotient.mk (Ideal.ofList g) (w 1)] at h'
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at h'
  have heq (x : MvPolynomial (Fin m) K ⧸ Ideal.ofList g) :
      x • (⊤ : Submodule _ _) = (Ideal.span {x} : Ideal T) := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
  exact ⟨h'.1, (Submodule.quotEquivOfEq _ _ (heq _)).isSMulRegular_congr _ |>.mp h'.2⟩

private theorem homogeneous_basis_quotient (J : Ideal (MvPolynomial (Fin m) K))
    [Module.Finite K (MvPolynomial (Fin m) K ⧸ J)] :
    ∃ (r : ℕ) (b : Module.Basis (Fin r) K (MvPolynomial (Fin m) K ⧸ J)),
      ∀ i, ∃ (p : MvPolynomial (Fin m) K) (j : ℕ),
        p.IsHomogeneous j ∧ Ideal.Quotient.mk J p = b i := by
  classical
  let Q := MvPolynomial (Fin m) K ⧸ J
  let H : Set Q := {x | ∃ (p : MvPolynomial (Fin m) K) (j : ℕ),
        p.IsHomogeneous j ∧ Ideal.Quotient.mk J p = x}
  have h : ⊤ ≤ Submodule.span K H := by
    intro x _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← sum_homogeneousComponent p, map_sum]
    exact (Submodule.span K H).sum_mem fun j _ =>
      Submodule.subset_span ⟨_, j, homogeneousComponent_isHomogeneous _ _, rfl⟩
  let b := Module.Basis.ofSpan h
  let A := (LinearIndepOn.extend (linearIndepOn_empty K (id : Q → Q)) (Set.empty_subset H))
  let _ : Finite ↑A := b.linearIndependent.finite
  let _ : Fintype ↑A := Fintype.ofFinite _
  let e := Fintype.equivFin ↑A
  refine ⟨_, b.reindex e, fun i => ?_⟩
  exact Module.Basis.ofSpan_subset h ⟨e.symm i, by simp [b]⟩

/-- Linear parameters on a two-dimensional complete intersection with a
prescribed graded line quotient. -/
theorem linearParameters :
    JointGeometry.Specs.GEO02_D03_A02_Parameters.linearParametersType.{u} := by
  classical
  intro K _ _ n d hn hd
  dsimp only
  intro g hlen hg hreg line hs hl _
  obtain ⟨w, hw, hline, hregular⟩ := chooseParameters g hreg (by omega)
    (fun f hf => positive_constant (by omega) (hg f hf)) line hs hl
  have hdim := zeroDimensional (g ++ [w 0, w 1]) hregular (by simp; omega)
  refine ⟨w, hw, hline, hregular, hdim, ?_⟩
  let S := MvPolynomial (Fin (n + 1)) K
  let I := Ideal.ofList g
  let J := Ideal.ofList (g ++ [w 0, w 1])
  let T := S ⧸ I
  let Q := S ⧸ J
  let R := Binary K
  let μ := Ideal.Quotient.mk I
  let param : R →ₐ[K] T := aeval (fun i => μ (w i))
  let _ : Algebra R T := param.toRingHom.toAlgebra
  let _ : Ring.KrullDimLE 0 Q := (Ring.krullDimLE_iff (n := 0)).mpr hdim.le
  let _ : Module.Finite K Q := (Module.finite_iff_krullDimLE_zero K Q).mpr inferInstance
  obtain ⟨r, b, hb⟩ := homogeneous_basis_quotient J
  choose p a ha hpb using hb
  have hij : I ≤ J := by simp [I, J]
  let q : T →ₐ[K] Q := Ideal.Quotient.factorₐ K hij
  have hqw (i : Fin 2) : q (μ (w i)) = 0 := by
    change Ideal.Quotient.mk J (w i) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (by fin_cases i <;> simp)
  let v : Fin r → T := fun i => μ (p i)
  have hb' : q ∘ v = b := funext hpb
  have hLI : LinearIndependent K (q ∘ v) := hb'.symm ▸ b.linearIndependent
  have hgen : Submodule.span R (Set.range v) = ⊤ :=
    generate_lifts g (fun f hf => ⟨d, hg f hf⟩) w hw p (fun i => ⟨a i, ha i⟩) b hpb
  have hsurj := (span_range_eq_top_iff_surjective_fintypeLinearCombination R v).mp hgen
  obtain ⟨hu, hv⟩ := regular_pair_quotient g w hregular
  have hinj := independent_lifts (fun i => μ (w i)) q hqw hu hv v hLI hsurj
  let e : (Fin r → R) ≃ₗ[R] T :=
    LinearEquiv.ofBijective (Fintype.linearCombination R v) ⟨hinj, hsurj⟩
  refine ⟨r, Module.Basis.ofEquivFun e.symm, fun i => ⟨a i, p i, ha i, ?_⟩⟩
  rw [Module.Basis.coe_ofEquivFun]
  change v i = Fintype.linearCombination R v (Pi.single i 1)
  rw [Fintype.linearCombination_apply_single, one_smul]

end
end JointGeometry.GEO02_D03_A02_Parameters
