import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C05_HOLE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C05_COMPACT_SOLVE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Identity
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.FormCalculus
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace Set Complex Filter
open scoped ContDiff Topology
namespace FourVolumes.AN05
open private invert axis T sliceCompact from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C05_COMPACT_SOLVE
variable {n : ℕ} {U D K : Set (Cn n)} {f g : Cn n → ℂ}

lemma HolomorphicOn.smoothReal (hf : HolomorphicOn f U) (ho : IsOpen U) :
    ContDiffOn ℝ ∞ f U := by
  suffices h : ContDiffOn ℂ ∞ f U from h.restrict_scalars ℝ
  apply contDiffOn_infty.mpr
  intro m
  induction m generalizing f with
  | zero => simpa using (powerDifferentiable hf).continuousOn
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho, contDiffOn_clm_apply]
    refine ⟨powerDifferentiable hf, by simp, fun v => ?_⟩
    have aux (j : Fin n) : HolomorphicOn (coordinateDeriv j f) U := by
      intro z hz
      obtain ⟨r, hr, c, hc⟩ := hf z hz
      obtain ⟨s, hs, b⟩ := ((Power.base hc).step j).holo z (fun i => by simpa using r.2 i)
      exact ⟨s, hs.trans hr, b⟩
    apply (show ContDiffOn ℂ m (fun z => ∑ j, v j * coordinateDeriv j f z) U from
      ContDiffOn.sum fun j _ => contDiffOn_const.mul (ih (aux j))).congr
    intro z hz
    have hd := (powerDifferentiable hf).differentiableAt (ho.mem_nhds hz)
    simp_rw [Power.coord hd.hasFDerivAt, ← smul_eq_mul, ← map_smul, ← map_sum]
    congr 1
    ext i
    simp [Finset.sum_apply, Pi.single_apply]

private lemma cr (hd : DifferentiableAt ℂ f x) (j : Fin n) : partialZBar j f x = 0 := by
  have h := hd.hasFDerivAt.restrictScalars ℝ
  have e : (Pi.single j I : Cn n) = I • (Pi.single j 1 : Cn n) := by
    ext i
    simp [Pi.single_apply]
  rw [partialZBar, partialX, partialY, h.differentiableAt.lineDeriv_eq_fderiv,
    h.differentiableAt.lineDeriv_eq_fderiv, h.fderiv, e]
  simp [smul_eq_mul, ← mul_assoc]

open FormCalculus
variable {W : Opens (Cn n)}
private lemma testBar (j : Fin n) (φ : SmoothTest W ℂ) :
    partialZBar j φ = ⇑(wirtinger testLine I j φ) := by
  funext x
  have e (v : Cn n) : lineDeriv ℝ φ x v = testLine v φ x :=
    (TestFunction.lineDerivCLM_apply_of_le (by simp)).symm
  simp only [partialZBar, partialX, partialY, e, wirtinger, LinearMap.smul_apply,
    LinearMap.add_apply]
  change _ = (2 : ℂ)⁻¹ * (_ + I * _)
  ring

private lemma barEq {x : Cn n} (h : f =ᶠ[𝓝 x] g) (j : Fin n) :
    partialZBar j f x = partialZBar j g x := by
  simp only [partialZBar, partialX, partialY, h.lineDeriv_eq]

private lemma solveLocal (hn : 2 ≤ n) (ho : IsOpen D) (hg : ContDiffOn ℝ ∞ g D)
    {L : Set (Cn n)} (hl : IsCompact L) (hs : L ⊆ D)
    (hz : ∀ x ∈ D \ L, ∀ j, partialZBar j g x = 0) :
    ∃ u : Cn n → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      (∀ x ∈ D, ∀ j, partialZBar j u x = partialZBar j g x) ∧
      ∀ x ∉ L, ∀ j, partialZBar j u x = 0 := by
  classical
  let a := fun j => D.indicator (partialZBar j g)
  have zero (x) (hx : x ∉ L) (j) : a j x = 0 := by
    by_cases h : x ∈ D
    · exact (indicator_of_mem h _).trans (hz x ⟨h, hx⟩ j)
    exact indicator_of_notMem h _
  let W : Opens (Cn n) := ⟨D, ho⟩
  have loc (x : Cn n) : ∃ φ : SmoothTest W ℂ, ∀ j,
      a j =ᶠ[𝓝 x] ⇑(wirtinger testLine I j φ) := by
    by_cases hx : x ∈ D
    · obtain ⟨V, b, hv, he⟩ := localTests (U := W) (fun _ _ => g) (fun _ _ => hg) x hx
      refine ⟨b ∅ ∅, fun j => ?_⟩
      rw [← testBar]
      filter_upwards [V.isOpen.mem_nhds hv, ho.mem_nhds hx] with y hy hd
      exact (indicator_of_mem hd _).trans (barEq ((V.isOpen.eventually_mem hy).mono
        fun z hz' => he ∅ ∅ hz') j)
    refine ⟨0, fun j => ?_⟩
    rw [map_zero]
    filter_upwards [hl.isClosed.isOpen_compl.mem_nhds (mt (@hs x) hx)] with y hy
    exact zero y hy j
  have smooth (j) : ContDiff ℝ ∞ (a j) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨φ, e⟩ := loc x
    exact (wirtinger testLine I j φ).contDiff.contDiffAt.congr_of_eventuallyEq (e j)
  have compact (j) : HasCompactSupport (a j) :=
    HasCompactSupport.of_support_subset_isCompact hl fun x hx =>
      by_contra fun h => hx (zero x h j)
  have closed (i j) : partialZBar i (a j) = partialZBar j (a i) := by
    funext x
    obtain ⟨φ, e⟩ := loc x
    rw [barEq (e j), barEq (e i), testBar, testBar,
      wirtinger_comm testLine (fun v w ψ => test_comm w v ψ) I I i j φ]
  obtain ⟨u, ⟨hu, hc, he⟩, -⟩ := compactSolve hn a smooth compact closed
  refine ⟨u, hu, hc, fun x hx j => ?_, fun x hx j => ?_⟩
  · rw [he]
    exact indicator_of_mem hx _
  · rw [he, zero x hx]

private lemma outsideProjection (ho : IsDomain D) {L : Set (Cn n)}
    (hl : IsCompact L) (hs : L ⊆ D) (k : Fin n) :
    (D \ (Function.eval k ⁻¹' (Function.eval k '' L))).Nonempty := by
  let p : Cn n → ℂ := Function.eval k
  by_contra h
  have e : p '' D = p '' L := by
    refine Subset.antisymm ?_ (image_mono hs)
    rintro _ ⟨x, hx, rfl⟩
    exact Classical.byContradiction fun hn => h ⟨x, hx, hn⟩
  have hc : IsCompact (p '' D) := e.symm ▸ hl.image (continuous_apply k)
  have cl : IsClopen (p '' D) := ⟨hc.isClosed, isOpenMap_eval k D ho.1⟩
  rw [cl.eq_univ (ho.2.nonempty.image p)] at hc
  exact noncompact_univ ℂ hc

private lemma barSub {x : Cn n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    partialZBar j (f - g) x = partialZBar j f x - partialZBar j g x := by
  have h := hf.hasFDerivAt.sub hg.hasFDerivAt
  unfold partialZBar partialX partialY
  simp only [h.differentiableAt.lineDeriv_eq_fderiv, hf.lineDeriv_eq_fderiv,
    hg.lineDeriv_eq_fderiv, h.fderiv, sub_apply]
  ring

theorem hartogsHole : Expected.hartogsHole := by
  intro n hn D K hd hkd hk hc f hf
  have ho := hd.1.sdiff hk.isClosed
  obtain ⟨M, hm, hkm, hmd⟩ := exists_compact_between hk hd.1 hkd
  obtain ⟨L, hl, hml, hld⟩ := exists_compact_between hm hd.1 hmd
  have hkl : K ⊆ L := (hkm.trans interior_subset).trans (hml.trans interior_subset)
  obtain ⟨χ, hχ, -, hs, h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hm.isClosed hml
  let g := fun z => (1 - (χ z : ℂ)) * f z
  have hg : ContDiffOn ℝ ∞ g D := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    by_cases h : x ∈ K
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [isOpen_interior.mem_nhds (hkm h)] with y hy
      simp [g, (h1 y).mp (interior_subset hy)]
    have hy : x ∈ D \ K := ⟨hx, h⟩
    exact (contDiffAt_const.sub (ofRealCLM.contDiff.comp hχ).contDiffAt).mul
      ((hf.smoothReal ho x hy).contDiffAt (ho.mem_nhds hy))
  have eq (x) (hx : x ∉ L) : g x = f x := by
    have h : χ x = 0 := by
      by_contra he
      exact hx (interior_subset (hs ▸ (show x ∈ Function.support χ from he) : x ∈ interior L))
    simp [g, h]
  have hz (x) (hx : x ∈ D \ L) (j) : partialZBar j g x = 0 := by
    have e : g =ᶠ[𝓝 x] f :=
      (hl.isClosed.isOpen_compl.eventually_mem hx.2).mono eq
    rw [barEq e]
    exact cr ((powerDifferentiable hf).differentiableAt
      (ho.mem_nhds ⟨hx.1, mt (@hkl x) hx.2⟩)) j
  obtain ⟨u, hu, cu, sol, uz⟩ := solveLocal hn hd.1 hg hl hld hz
  have extH : HolomorphicOn (g - u) D := by
    apply holomorphicOfCR hd.1 ((hg.sub hu.contDiffOn).of_le (by simp))
    intro x hx j
    change partialZBar j (g - u) x = 0
    rw [barSub (((hg x hx).contDiffAt (hd.1.mem_nhds hx)).differentiableAt (by simp))
      (hu.differentiable (by simp) x), sol x hx, sub_self]
  -- On every first-coordinate line missing L, inversion gives u = 0.
  let i : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨1, by omega⟩
  have hki : k ≠ i := by simp [k, i]
  let p : Cn n → ℂ := Function.eval k
  let V := D \ (p ⁻¹' (p '' L))
  have hv : IsOpen V :=
    hd.1.sdiff ((hl.image (continuous_apply k)).isClosed.preimage (continuous_apply k))
  have ne : V.Nonempty := outsideProjection hd hl hld k
  have out {x} (hx : x ∈ V) : x ∉ L := fun h => hx.2 ⟨x, h, rfl⟩
  have sub : V ⊆ D \ K := fun x hx => ⟨hx.1, mt (@hkl x) (out hx)⟩
  have agree : EqOn (g - u) f V := by
    intro x hx
    have vanish (w : ℂ) : partialZBar i u (x + axis i w) = 0 := by
      apply uz
      intro h
      apply hx.2
      refine ⟨_, h, ?_⟩
      change (x + (Pi.single i w : Cn n)) k = x k
      simp [hki]
    rw [Pi.sub_apply, eq x (out hx), ← invert hu i x (sliceCompact cu i x)]
    simp only [T, cauchyTransform, vanish, zero_div, MeasureTheory.integral_zero, mul_zero,
      sub_zero]
  have nonempty := ne.mono sub
  have agreeAll := identityOnDomain ho ⟨nonempty, hc⟩
    ((holomorphicIff ho).mpr ((powerDifferentiable extH).mono sdiff_subset)) hf hv ne sub agree
  refine ⟨g - u, extH, agreeAll, fun G hG e => ?_⟩
  exact identityOnDomain hd.1 hd.2 hG extH ho nonempty sdiff_subset (e.trans agreeAll.symm)

end FourVolumes.AN05
