import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C04_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C04_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ExpBlocks
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.RingTheory.AlgebraTower
import Batteries.Tactic.OpenPrivate

open Matrix D13Unified Module
open scoped Matrix.Norms.Operator ComplexConjugate ENat
namespace FourVolumes.EQ02.C04_07
noncomputable section
set_option backward.isDefEq.respectTransparency false
open private action from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ExpBlocks

theorem constant : Types.constant := by
  intro K _ n I A s hs t ht
  have hc := C04_06.pairwiseCommute I (fun _ => A) continuousOn_const
    (fun _ _ _ _ => Commute.refl A) s hs
  simpa [linearExponential] using
    (C04_06.commuting I (fun _ => A) continuousOn_const s hs hc t ht).2

theorem blocks : Types.blocks :=
  ⟨ExpBlocks.complexBlock, ExpBlocks.realBlock, ExpBlocks.jordanBasis, ExpBlocks.powerKernels⟩

variable {n : ℕ}
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev T (A : M n) : End ℂ (Fin n → ℂ) := toLinAlgEquiv' A

private lemma mem (A : M n) (z : ℂ) (k : ℕ∞) (v : Fin n → ℂ) :
    v ∈ (T A).genEigenspace z k ↔ ∃ l : ℕ, l ≤ k ∧ ((A - z • 1)^l) *ᵥ v = 0 := by
  rw [End.mem_genEigenspace]
  simp only [LinearMap.mem_ker]
  have e (l : ℕ) : ((T A - z • 1)^l) v = ((A - z • 1)^l) *ᵥ v := by
    change _ = toLinAlgEquiv' ((A - z • 1)^l) v
    rw [map_pow, map_sub, map_smul, map_one]
  simp_rw [e]

private lemma transfer (A : M n) (z : ℂ) (h : ℝ) (hh : h ≠ 0)
    (v : Fin n → ℂ) (m : ℕ) (hv : ((A - z • 1)^m) *ᵥ v = 0) (l : ℕ) :
    (((linearExponential A h - Complex.exp (z * h) • 1)^l) *ᵥ v = 0 ↔
      ((A - z • 1)^l) *ᵥ v = 0) ∧
    ∀ μ : ℂ, μ ≠ Complex.exp (z * h) →
      (((linearExponential A h - μ • 1)^l) *ᵥ v = 0 ↔ v = 0) := by
  cases l with
  | zero => simp
  | succ l =>
    simpa only [add_sub_cancel] using
      ExpBlocks.powerKernels (A - z • 1) z m h hh v hv _ (Nat.succ_pos l)

theorem fibers : Types.fibers := by
  intro n A h hh μ k F
  refine ⟨((T A).independent_genEigenspace k).comp Subtype.val_injective, ?_⟩
  let B := linearExponential A h
  have hc : Commute (T B) (T A) :=
    (show Commute B A from ((Commute.refl A).smul_left h).exp_left).map toLinAlgEquiv'
  have inv : ∀ x ∈ (T B).genEigenspace μ k, T A x ∈ (T B).genEigenspace μ k :=
    fun _ hx => End.mapsTo_genEigenspace_of_comm hc μ k hx
  apply le_antisymm
  · refine (Submodule.eq_iSup_inf_genEigenspace ⊤ inv
      (T A).iSup_maxGenEigenspace_eq_top).le.trans ?_
    apply iSup_le
    intro z v hv
    obtain ⟨l,hl,he⟩ := (mem B μ k v).mp hv.1
    obtain ⟨m,_,hm⟩ := (mem A z ⊤ v).mp hv.2
    have H := transfer A z h hh v m hm l
    by_cases e : μ = Complex.exp (z * h)
    · apply Submodule.mem_iSup_of_mem (p := F) ⟨z,e.symm⟩
      rw [e] at he
      exact (mem A z k v).mpr ⟨l,hl,H.1.mp he⟩
    · rw [(H.2 μ e).mp he]
      exact Submodule.zero_mem _
  · apply iSup_le
    rintro ⟨z,e⟩ v hv
    obtain ⟨l,hl,he⟩ := (mem A z k v).mp hv
    apply (mem B μ k v).mpr
    refine ⟨l,hl,?_⟩
    rw [← e]
    exact (transfer A z h hh v l he l).1.mpr he

theorem collision : Types.collision := by
  unfold Types.collision
  intro d A
  have he : linearExponential A 1 = 1 := by
    rw [linearExponential, one_smul, show A = diagonal d from rfl, Matrix.exp_diagonal]
    have ed : NormedSpace.exp d = 1 := by
      funext i
      change Pi.evalRingHom (fun _ : Fin 2 => ℂ) i (NormedSpace.exp d) = (1 : ℂ)
      rw [NormedSpace.map_exp _ (continuous_apply i), ← Complex.exp_eq_exp_ℂ]
      change Complex.exp (d i) = 1
      fin_cases i
      · exact Complex.exp_zero
      · exact Complex.exp_two_pi_mul_I
    rw [ed]
    rfl
  refine ⟨he, ?_, ?_, ?_⟩
  · change (0 : ℂ) ≠ 2 * Real.pi * Complex.I
    exact Ne.symm (by exact mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  · intro i
    rw [show A = diagonal d from rfl, diagonal_mulVec_single]
    funext j
    by_cases hj : j = i <;> simp [hj]
  · rw [he, show (fun i : Fin 2 => Pi.single i (1 : ℂ)) = ⇑(Pi.basisFun ℂ (Fin 2))
        from funext (fun i => (Pi.basisFun_apply _ _ i).symm), Basis.span_eq]
    ext v
    simp

private lemma realEntries (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    complexMatrix A i j = (A i j : ℂ) := by
  simp [complexMatrix]

private lemma conjugate (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ)
    (v : Fin n → ℂ) (hv : v ∈ complexGeneralizedEigenspace A z) :
    (fun i => conj (v i)) ∈ complexGeneralizedEigenspace A (conj z) := by
  obtain ⟨l,hl,hv⟩ := (mem (complexMatrix A) z ⊤ v).mp hv
  apply (mem (complexMatrix A) (conj z) ⊤ _).mpr
  refine ⟨l,hl,?_⟩
  let f : ℂ →+* ℂ := (starRingEnd ℂ)
  have e : f.mapMatrix (complexMatrix A - z • 1) = complexMatrix A - conj z • 1 := by
    ext i j
    change conj ((complexMatrix A - z • 1) i j) = _
    by_cases hij : i = j <;> simp [realEntries, hij]
  rw [← e, ← map_pow]
  funext i
  exact (f.map_mulVec _ v i).symm.trans (by rw [hv]; exact map_zero f)

theorem paired : Types.paired := by
  intro n A z hz E
  refine ⟨conjugate A z, ?_⟩
  intro ι b
  let R : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi (fun i => Complex.reLm.comp (LinearMap.proj i))
  let L : E z →ₗ[ℝ] (Fin n → ℝ) := R.comp ((E z).subtype.restrictScalars ℝ)
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    have hc := conjugate A z v.val v.property
    have neg : (fun i => conj (v.val i)) = -v.val := by
      funext i
      have hi : (v.val i).re = 0 := congrFun hv i
      apply Complex.ext <;> simp [hi]
    rw [neg] at hc
    have hd : Disjoint (E z) (E (conj z)) :=
      (T (complexMatrix A)).independent_maxGenEigenspace.pairwiseDisjoint hz
    exact Subtype.ext (Submodule.disjoint_def.mp hd _ v.property (neg_mem_iff.mp hc))
  have ran : LinearMap.range L =
      ((E z ⊔ E (conj z)).restrictScalars ℝ).map R := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v.val, (show v.val ∈ E z ⊔ E (conj z) from
        Submodule.mem_sup_left v.property), rfl⟩
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp
        (show v ∈ E z ⊔ E (conj z) from hv)
      have hw' : (fun i => conj (w i)) ∈ E z := by
        simpa only [starRingEnd_self_apply] using conjugate A (conj z) w hw
      refine ⟨⟨_, (E z).add_mem hu hw'⟩, ?_⟩
      funext i
      change (u i + conj (w i)).re = (u i + w i).re
      simp
  let e := (LinearEquiv.ofInjective L inj).trans (LinearEquiv.ofEq _ _ ran)
  refine ⟨(Complex.basisOneI.smulTower b).map e, ?_⟩
  intro j i
  simp only [Basis.map_apply, Basis.smulTower_apply, Complex.coe_basisOneI]
  change ((1 : ℂ) * ((b j).val i)).re = _ ∧ (Complex.I * ((b j).val i)).re = _
  simp

private lemma expReal (A : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    linearExponential (complexMatrix A) h = (linearExponential A h).map Complex.ofReal := by
  let f : Matrix (Fin n) (Fin n) ℝ →+* M n := Complex.ofRealHom.mapMatrix
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    exact Complex.continuous_ofReal.comp (continuous_apply_apply i j)
  have e : f (h • A) = h • complexMatrix A := by
    ext i j
    change ((h * A i j : ℝ) : ℂ) = h • complexMatrix A i j
    simp [realEntries, Complex.real_smul]
  exact (congrArg NormedSpace.exp e.symm).trans
    (NormedSpace.map_exp f hf (h • A)).symm

theorem oscillations : Types.oscillations := by
  intro n A z v hv
  obtain ⟨m,_,hm⟩ := (mem (complexMatrix A) z ⊤ v).mp hv
  let N := complexMatrix A - z • 1
  let c := fun j : ℕ => ((j.factorial : ℝ)⁻¹) • ((N^j) *ᵥ v)
  refine ⟨m,c,?_⟩
  intro h i w
  have formula : w = ∑ j ∈ Finset.range m, Complex.exp (z * h) • (h^j • c j) := by
    have H := action N z h v m hm
    rw [show z • 1 + N = complexMatrix A from add_sub_cancel _ _, Finset.smul_sum] at H
    simpa only [c, smul_smul, div_eq_mul_inv] using H
  have parts : (linearExponential A h *ᵥ (fun l => (v l).re)) i = (w i).re ∧
      (linearExponential A h *ᵥ (fun l => (v l).im)) i = (w i).im := by
    dsimp [w]
    rw [expReal]
    simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum]
  refine ⟨parts.1,parts.2,?_⟩
  rw [formula, Finset.sum_apply, Complex.re_sum, Complex.im_sum]
  constructor <;> apply Finset.sum_congr rfl <;> intro j hj <;>
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.exp_re, Complex.exp_im, Complex.smul_re, Complex.smul_im,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring
end
end FourVolumes.EQ02.C04_07
