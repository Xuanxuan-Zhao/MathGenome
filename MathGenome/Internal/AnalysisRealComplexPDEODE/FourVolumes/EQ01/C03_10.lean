import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C03_10
noncomputable section
open Filter Topology Polynomial
open scoped ContDiff
namespace FourVolumes.EQ01.C03_10
open Spatial.Spec
variable {n : ℕ} (i j : Fin n) (p : Space n)
local notation "e" => P102.U4.coordinateVector n

private def part (L : Space n →L[ℝ] ℂ) (p : Space n) (k : ℕ) (c : ℂ) (x : Space n) :=
  (L (x-p) ^ k * c).re

private lemma diffPart (L : Space n →L[ℝ] ℂ) (p : Space n) (k : ℕ) (c : ℂ) (v : Space n) :
    (fun x => fderiv ℝ (part L p k c) x v) = part L p (k-1) (c * k * L v) := by
  funext x
  have h : HasFDerivAt (fun y => L (y-p)) L x := by
    simpa [Function.comp_def] using (L.hasFDerivAt (x := x-p)).comp x ((hasFDerivAt_id x).sub_const p)
  rw [show part L p k c = Complex.reCLM ∘ (fun y => L (y-p)^k * c) from rfl,
    (Complex.reCLM.hasFDerivAt.comp x ((h.pow k).mul_const c)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    smul_eq_mul, nsmul_eq_mul, Complex.reCLM_apply, part]
  congr 1
  ring

private lemma coord (l : Fin n) : plane i j (e l) =
    (if l = i then 1 else 0) + Complex.I * (if l = j then 1 else 0) := by
  by_cases hi : l = i <;> by_cases hj : l = j <;>
    simp [plane, P102.U4.coordinateVector, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, hi, hj, eq_comm] <;> split <;> simp

private lemma harmonic (hij : i ≠ j) (k : ℕ) :
    laplacian (harmonicPoly i j p k) = 0 := by
  have hu : harmonicPoly i j p k = part (plane i j) p k 1 := by
    ext; simp [harmonicPoly, part]
  rw [hu]
  funext x
  let u := part (plane i j) p k 1
  have hd (l : Fin n) : multiPartial u {l,l} x =
      part (plane i j) p (k-1-1) (1 * k * plane i j (e l) * ↑(k-1 : ℕ) * plane i j (e l)) x := by
    change P102.U4.partialWord u (({l,l} : Multiset (Fin n)).sort (· ≤ ·)) x = _
    rw [Multiset.insert_eq_cons, Multiset.sort_cons l {l} (· ≤ ·) (by simp),
      Multiset.sort_singleton]
    change fderiv ℝ (fun y => fderiv ℝ u y (e l)) x (e l) = _
    unfold u
    rw [diffPart]
    exact congrFun (diffPart ..) x
  change ∑ l : Fin n, multiPartial u {l,l} x = 0
  rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Fin n)))]
  · rw [Finset.sum_pair hij, hd, hd, coord, coord]
    simp [hij, Ne.symm hij, part]
  · intro l _ hl
    simp at hl
    rw [hd]
    simp [coord, hl.1, hl.2, part]

private lemma independent (hij : i ≠ j) (Ω : Domain n) (hp : p ∈ Ω) :
    LinearIndependent ℝ (fun k : ℕ => fun x : Ω => harmonicPoly i j p k x) := by
  rw [linearIndependent_iff']
  intro s g hg k hk
  have h : ∀ᶠ t : ℝ in 𝓝 0, p + t • e i ∈ Ω :=
    (show Continuous (fun t : ℝ => p + t • e i) by fun_prop).continuousAt
      (Ω.isOpen.mem_nhds (by simpa))
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  have hz : ∑ l ∈ s, C (g l) * X ^ l = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioo_infinite (hab.1.trans hab.2)).mono
    intro t ht
    have H := congrFun hg (⟨p + t • e i, hs ht⟩ : Ω)
    change eval t _ = eval t _
    simpa [eval_finsetSum, Finset.sum_apply, harmonicPoly, coord, hij,
      Complex.real_smul, ← Complex.ofReal_pow] using H
  have H := congrArg (fun P : ℝ[X] => P.coeff k) hz
  simpa [finsetSum_coeff, coeff_C_mul_X_pow, hk] using H

theorem kernel : KernelStatement := by
  intro n hn Ω hΩ
  obtain ⟨p,hp⟩ := hΩ
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  refine ⟨i,j,p,hij,hp,independent i j p hij Ω hp, ?_⟩
  intro k
  refine ⟨?_, harmonic i j p hij k, ?_, ?_⟩
  · unfold harmonicPoly
    exact Complex.reCLM.contDiff.comp (f := fun x => plane i j (x-p)^k) (by fun_prop)
  · intro x _
    rw [harmonic i j p hij]
    change ∑ l : Fin n, P102.U4.partialWord (fun _ => (0 : ℝ))
      (({l,l} : Multiset (Fin n)).sort (· ≤ ·)) x = 0
    apply Finset.sum_eq_zero
    intro l _
    rw [Multiset.insert_eq_cons, Multiset.sort_cons l {l} (· ≤ ·) (by simp),
      Multiset.sort_singleton]
    simp [P102.U4.partialWord]
  · intro x _
    rw [harmonic i j p hij]
    simp

private lemma modeD (a : ℝ) (A B : ℂ) :
    deriv (mode a A B) = mode a (B - a*A) (-a*B) := by
  funext r
  have h := (((hasDerivAt_id' r).ofReal_comp.const_mul B).const_add A).mul
    (((hasDerivAt_id' r).const_mul (-a)).exp.ofReal_comp)
  unfold mode
  refine h.deriv.trans ?_
  push_cast
  ring

private lemma modeN (a : ℝ) (A B : ℂ) :
    normal a (mode a A B) = mode a (-2*a*B) 0 := by
  funext r
  unfold normal
  rw [modeD, modeD]
  unfold mode
  ring

private lemma decay (a : ℝ) (ha : 0 < a) (A B : ℂ) :
    Tendsto (mode a A B) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun r : ℝ => Real.exp (-a*r)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha
  have h₁ : Tendsto (fun r : ℝ => r * Real.exp (-a*r)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha
  have h := ((Complex.continuous_ofReal.continuousAt.tendsto.comp h₀).const_mul A).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp h₁).const_mul B)
  unfold mode
  simpa [Function.comp_def, add_mul, mul_assoc] using h

private lemma smoothMode (a : ℝ) (A B : ℂ) : ContDiff ℝ ∞ (mode a A B) := by
  change ContDiff ℝ ∞ (fun r : ℝ => (A + B * Complex.ofRealCLM r) *
    Complex.ofRealCLM (Real.exp (-a*r)))
  fun_prop

private lemma biharmonic (a : ℝ) (A B : ℂ) :
    normal a (normal a (mode a A B)) = 0 := by
  rw [modeN, modeN]
  funext r; simp [mode]

theorem frozen : FrozenStatement := by
  intro a ha
  refine ⟨?_, fun z => by ring, ?_⟩
  · intro H
    have h := H (mode a 1 0) (smoothMode ..) (decay a ha 1 0)
      (fun r _ => congrFun (biharmonic a 1 0) r)
      (by rw [modeN]; simp [mode]) (by rw [modeN, modeD]; simp [mode]) 1 one_pos
    simp [mode, Real.exp_ne_zero] at h
  · intro A B
    dsimp only
    refine ⟨smoothMode .., decay a ha A B, ?_, biharmonic .., ?_, ?_, ?_⟩
    · intro r
      rw [modeN]
      simp [mode]
    · rw [modeN]
      simp [mode]
    · rw [modeN, modeD]
      simp [mode]
      ring
    · rw [modeD]
      simp [mode]
      rintro rfl
      simp

theorem frequencies : FrequencyStatement := by
  intro n hn
  let i : Fin (n-1) := ⟨0, by omega⟩
  refine ⟨⟨EuclideanSpace.single i 1, ?_⟩, fun ξ h => (frozen _ (norm_pos_iff.mpr h)).1⟩
  simp

end FourVolumes.EQ01.C03_10
