import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C01_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.PhaseChart
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.MetricAdjoint
import Batteries.Tactic.OpenPrivate
namespace FourVolumes.EQ01.C01_03
open private sw wsum expandTerm cmap from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.MetricAdjoint
open private permW from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.PhaseChart
noncomputable section
open Spatial.Spec Symbols.Spec MetricAdjoint.Spec Matrix
open scoped ContDiff
variable {n N M R m k : ℕ} {Ω : Domain n} {x : Space n}

private def plus (a : Index n m) (b : Index n k) : Index n (m+k) :=
  ⟨⟨a.1.val + b.1.val, by omega⟩, ⟨a.2.val + b.2.val, by simp⟩⟩

private def shift (m : ℕ) (b : Index n k) :
    Jet ℂ n N (m+k) →ₗ[ℂ] Jet ℂ n N m :=
  LinearMap.pi fun a => LinearMap.proj (plus a b)

private lemma shiftJet (hx : x ∈ Ω) (u : Field n N) (hu : Smooth Ω u) (b : Index n k) :
    shift m b (jet (m+k) u x) = jet m (fun y => jet k u y b) x := by
  funext a j
  let l := a.2.val.sort (· ≤ ·)
  let r := b.2.val.sort (· ≤ ·)
  let s := (a.2.val + b.2.val).sort (· ≤ ·)
  change P102.U4.partialWord (fun y => u y j) s x =
    P102.U4.partialWord (P102.U4.partialWord (fun y => u y j) r) l x
  rw [← P102.U4.partialWord_append]
  apply permW _ (((hu j).contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (by simp))
  apply Multiset.coe_eq_coe.mp
  rw [← Multiset.coe_add]
  simp [s,l,r]

private def waveJet (m : ℕ) (ξ : Space n) (v : Fin N → ℂ) : Jet ℂ n N m :=
  fun a => if a.1.val = m then frequencyPower a.2.val ξ • v else 0

private def applyJet (A : Coefficients ℂ n M R m) (x : Space n) :
    Jet ℂ n M m →ₗ[ℂ] (Fin R → ℂ) :=
  ∑ a, (A x a).mulVecLin.comp (LinearMap.proj a)

private lemma apply_eq (A : Coefficients ℂ n M R m) (z : Jet ℂ n M m) :
    applyJet A x z = ∑ a, A x a *ᵥ z a := by
  simp [applyJet]

private lemma onWave (A : Coefficients ℂ n M R m) (ξ : Space n) (v : Fin M → ℂ) :
    applyJet A x (waveJet m ξ v) = principalSymbol A x ξ *ᵥ v := by
  rw [apply_eq]
  simp only [principalSymbol, degreeSymbol, cmap, Matrix.sum_mulVec, smul_mulVec]
  simp only [
    Finset.sum_filter, waveJet, apply_ite (Matrix.mulVec _), mulVec_zero, mulVec_smul]

private lemma recover (L : Jet ℂ n N m →ₗ[ℂ] (Fin R → ℂ)) :
    ∃ c : Index n m → Matrix (Fin R) (Fin N) ℂ, ∀ z, ∑ a, c a *ᵥ z a = L z := by
  classical
  refine ⟨fun a => (L.comp (LinearMap.single ℂ _ a)).toMatrix', fun z => ?_⟩
  simp only [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, ← map_sum]
  congr 1
  funext a
  simp [Finset.sum_apply, Pi.single_apply]

private lemma prolong (hx : x ∈ Ω) (B : Coefficients ℂ n N M k)
    (hB : ∀ b i j, ContDiffOn ℝ ∞ (fun y => B y b i j) Ω) :
    ∃ D : Jet ℂ n N (m+k) →ₗ[ℂ] Jet ℂ n M m,
      (∀ u, Smooth Ω u → D (jet (m+k) u x) = jet m (action B u) x) ∧
      ∀ ξ v, D (waveJet (m+k) ξ v) = waveJet m ξ (principalSymbol B x ξ *ᵥ v) := by
  choose L hL tL using fun (a : Index n m) b i j => expandTerm hx a j _ (hB b i j)
  refine ⟨LinearMap.pi fun a => LinearMap.pi fun i =>
    ∑ b, ∑ j, (L a b i j).comp (shift m b), ?_, ?_⟩
  · intro u hu
    funext a i
    simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, shiftJet hx u hu]
    let f := fun b j y => B y b i j * jet k u y b j
    have hf (b j) : ContDiffOn ℝ ∞ (f b j) Ω := (hB b i j).mul (sw (hu j) _)
    let l := a.2.val.sort (· ≤ ·)
    have e := wsum (fun b => ContDiffOn.sum (s := Finset.univ) (fun j _ => hf b j)) l x hx
    simp only [jet, action, Finset.sum_apply, mulVec, dotProduct]
    refine Eq.trans ?_ e.symm
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [wsum (hf b) l x hx]
    exact Finset.sum_congr rfl fun j _ =>
      (hL a b i j (fun y => jet k u y b) (fun t => sw (hu t) _)).symm
  · intro ξ v
    have hz (b : Index n k) (a : Index n m) (ha : a.1.val < m) :
        shift m b (waveJet (m+k) ξ v) a = 0 := by
      change waveJet (m+k) ξ v (plus a b) = 0
      exact ite_eq_right (by change a.1.val + b.1.val ≠ m+k; omega)
    funext a i
    rw [← onWave, apply_eq]
    simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      tL _ _ _ _ _ (hz _)]
    simp only [shift, LinearMap.pi_apply, LinearMap.proj_apply, waveJet, plus]
    by_cases ha : a.1.val = m
    · simp only [ha, ↓reduceIte, Nat.add_left_cancel_iff, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hb : b.1.val = k
      · simp [hb, frequencyPower, pow_add, Finset.prod_mul_distrib]
        ring
      · simp [hb]
    · rw [ite_eq_right ha]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j _ => ?_
      simp [show a.1.val + b.1.val ≠ m+k by omega]

theorem composition : Spec.Composition := by
  classical
  intro n N M R m k Ω A B hB
  have ex (x : Space n) : ∃ D : Jet ℂ n N (m+k) →ₗ[ℂ] Jet ℂ n M m, x ∈ Ω →
      (∀ u, Smooth Ω u → D (jet (m+k) u x) = jet m (action B u) x) ∧
      ∀ ξ v, D (waveJet (m+k) ξ v) = waveJet m ξ (principalSymbol B x ξ *ᵥ v) := by
    by_cases hx : x ∈ Ω
    · obtain ⟨D,h⟩ := prolong (m := m) hx B hB
      exact ⟨D,fun _ => h⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose D hD using ex
  choose C hC using fun x => recover ((applyJet A x).comp (D x))
  refine ⟨C, fun x hx => ⟨?_, ?_⟩⟩
  · intro u hu
    unfold action
    rw [hC, LinearMap.comp_apply, (hD x hx).1 u hu, apply_eq]
  · intro ξ
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← onWave, apply_eq, hC, LinearMap.comp_apply, (hD x hx).2, onWave, mulVec_mulVec]

private lemma firstSymbol (D : Matrix (Fin 2) (Fin 2) ℂ) (x ξ : Space 1) :
    principalSymbol (Spec.first D) x ξ = (Complex.I * (ξ 0 : ℂ)) • D := by
  let a : Index 1 1 := ⟨1, ⟨{0}, by simp⟩⟩
  unfold principalSymbol degreeSymbol
  rw [Finset.sum_eq_single_of_mem a (by simp [a])]
  · simp [Spec.first, a, frequencyPower, cmap]
  intro b hb hne
  have he : b.1.val = 1 := (Finset.mem_filter.mp hb).2
  have hn : b.2.val ≠ {0} := by
    intro h
    apply hne
    apply Sigma.ext
    · exact Fin.ext he
    · exact (Subtype.heq_iff_coe_eq (p := fun s : Multiset (Fin 1) => s.card = b.1.val)
        (q := fun s => s.card = a.1.val) (by simp [he,a])).mpr h
  simp only [cmap, Spec.first, ite_eq_right hn, smul_zero]

theorem cancellation : Spec.Cancellation := by
  dsimp only [Spec.Cancellation]
  simp only [firstSymbol]
  constructor
  · intro x ξ
    rw [Matrix.smul_mul, Matrix.mul_smul, diagonal_mul_diagonal]
    have h : (fun j : Fin 2 => (![1,0] j : ℂ) * ![0,1] j) = 0 := by
      funext j
      fin_cases j <;> simp
    rw [h]
    simp
  · refine ⟨0, WithLp.toLp 2 (fun _ => 1), ?_, ?_⟩
    · intro h
      have := congrArg (fun D => D 0 0) h
      simp at this
    · intro h
      have := congrArg (fun D => D 1 1) h
      simp at this

theorem symbolCalculus : Spec.Statement :=
  ⟨PhaseChart.phase, PhaseChart.chart, composition, cancellation, MetricAdjoint.metricAdjoint⟩

end
end FourVolumes.EQ01.C01_03
