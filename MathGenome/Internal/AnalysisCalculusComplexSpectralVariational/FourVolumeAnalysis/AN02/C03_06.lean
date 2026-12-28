import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C03_06
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set Filter Topology
open scoped ContDiff
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C04.ConstantRank
open Specs.D04.C04.RegularLevel.Model
open Specs.FourVolumeAnalysis.AN02.RankExample
namespace FourVolumeAnalysis.AN02.RankExample

private theorem pairRows (p : E 3) (g : E 3 → ℝ) (L : E 3 →L[ℝ] ℝ)
    (hg : HasFDerivAt g L p) :
    let f := fun q : E 3 => (!₂[q 0, g q] : E 2)
    DifferentiableAt ℝ f p ∧
      ∀ v, (fderiv ℝ f p v) 0 = v 0 ∧ (fderiv ℝ f p v) 1 = L v := by
  intro f
  have h := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p 0
  have hd : DifferentiableAt ℝ f p := by
    apply (differentiableAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact h.differentiableAt
    · exact hg.differentiableAt
  refine ⟨hd, fun v => ?_⟩
  have row := fun i : Fin 2 =>
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (f p) i).comp p hd.hasFDerivAt
  exact ⟨congrArg (fun L : E 3 →L[ℝ] ℝ => L v) ((row 0).unique h),
    congrArg (fun L : E 3 →L[ℝ] ℝ => L v) ((row 1).unique hg)⟩

private def Rows (f : E 3 → E 2) (p : E 3) (a b : ℝ) : Prop :=
  DifferentiableAt ℝ f p ∧ ∀ v, (fderiv ℝ f p v) 0 = v 0 ∧
    (fderiv ℝ f p v) 1 = a * v 0 + b * v 1

private theorem rowsG (p : E 3) : Rows G p (p 1) (p 0) := by
  have h := pairRows p _ _ ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p 0).mul
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p 1))
  exact ⟨h.1, fun v => ⟨(h.2 v).1, (h.2 v).2.trans (add_comm _ _)⟩⟩

private theorem rowsH (p : E 3) : Rows H p 0 (2 * p 1) := by
  have hy := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p 1
  have h := pairRows p _ _ (hy.mul hy)
  unfold H
  simp only [pow_two]
  refine ⟨h.1, fun v => ⟨(h.2 v).1, (h.2 v).2.trans ?_⟩⟩
  change p 1 * v 1 + p 1 * v 1 = _
  ring

private theorem eqTwo (u v : E 2) (h : u 0 = v 0) (k : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h
  · exact k

variable {f : E 3 → E 2} {p : E 3} {a b : ℝ}

private theorem one (h : Rows f p a 0) : rankAt f p = 1 ∧ kernel f p = plane := by
  let w : E 2 := !₂[1, a]
  have hw : w ≠ 0 := fun e => one_ne_zero (α := ℝ) (congrArg (fun u : E 2 => u 0) e)
  have e (v : E 3) : fderiv ℝ f p v = v 0 • w := by
    apply eqTwo
    · rw [(h.2 v).1]
      exact (mul_one _).symm
    · rw [(h.2 v).2, zero_mul, add_zero]
      exact mul_comm _ _
  have hr : LinearMap.range (fderiv ℝ f p).toLinearMap = Submodule.span ℝ {w} := by
    ext u
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v 0, (e v).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨!₂[t,0,0], e !₂[t,0,0]⟩
  unfold rankAt
  rw [hr]
  refine ⟨finrank_span_singleton hw, ?_⟩
  ext v
  change fderiv ℝ f p v = 0 ↔ v 0 = 0
  simp [e, hw]

private theorem onto (h : Rows f p a b) (hb : b ≠ 0) :
    Function.Surjective (fderiv ℝ f p) := by
  intro u
  let v : E 3 := !₂[u 0, (u 1 - a * u 0) / b, 0]
  refine ⟨v, eqTwo _ _ (h.2 v).1 ?_⟩
  rw [(h.2 v).2]
  change a * u 0 + b * ((u 1 - a * u 0) / b) = u 1
  field_simp
  ring

private theorem chartOnto (Ψ : OpenPartialHomeomorph (E 2) (E 2))
    {y : E 2} (hy : y ∈ Ψ.source) {r : ℕ∞ω} (hr : 1 ≤ r)
    (h : ContDiffOn ℝ r Ψ Ψ.source) (k : ContDiffOn ℝ r Ψ.symm Ψ.target) :
    DifferentiableAt ℝ Ψ y ∧ Function.Surjective (fderiv ℝ Ψ y) := by
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp : (0 : ℕ∞ω) < 1) hr)
  have d := (h.differentiableOn hr0 y hy).differentiableAt (Ψ.open_source.mem_nhds hy)
  have ht := Ψ.map_source hy
  have di := (k.differentiableOn hr0 _ ht).differentiableAt (Ψ.open_target.mem_nhds ht)
  have hd := d.hasFDerivAt
  have hd' : HasFDerivAt Ψ (fderiv ℝ Ψ y) (Ψ.symm (Ψ y)) := by
    rwa [Ψ.left_inv hy]
  have he : (Ψ ∘ Ψ.symm) =ᶠ[𝓝 (Ψ y)] id :=
    (Ψ.open_target.eventually_mem ht).mono fun z hz => Ψ.right_inv hz
  have e := ((hd'.comp (Ψ y) di.hasFDerivAt).congr_of_eventuallyEq he.symm).unique
    (hasFDerivAt_id _)
  exact ⟨d, fun v => ⟨fderiv ℝ Ψ.symm (Ψ y) v,
    congrArg (fun L : E 2 →L[ℝ] E 2 => L v) e⟩⟩

private theorem obstruct (h : Rows f p a 0)
    (near : ∀ s ∈ 𝓝 p, ∃ q ∈ s, DifferentiableAt ℝ f q ∧
      Function.Surjective (fderiv ℝ f q)) : obstruction f p := by
  refine ⟨(one h).1, (one h).2, ?_, ?_⟩
  · intro s hs
    obtain ⟨q,hq,_,hq'⟩ := near s hs
    refine ⟨q,hq,?_⟩
    unfold rankAt
    rw [LinearMap.range_eq_top.mpr hq', finrank_top, finrank_euclideanSpace_fin]
  rintro r hr ⟨Φ,Ψ,hp,_,_,_,_,_,_,hΨ,hi,hm,hn⟩
  obtain ⟨q,hq,d,sur⟩ := near Φ.source (Φ.open_source.mem_nhds hp)
  obtain ⟨dΨ,sΨ⟩ := chartOnto Ψ (hm hq) hr hΨ hi
  have hd := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Ψ (f q)) 1).comp q
    (dΨ.hasFDerivAt.comp q d.hasFDerivAt)
  have he : (fun _ : E 3 => (0 : ℝ)) =ᶠ[𝓝 q] fun x => Ψ (f x) 1 := by
    filter_upwards [Φ.open_source.mem_nhds hq] with x hx
    have e := hn (Φ x) (Φ.map_source hx)
    rw [Φ.left_inv hx] at e
    rw [e]
    rfl
  have e := (hd.congr_of_eventuallyEq he).unique (hasFDerivAt_const (0 : ℝ) q (𝕜 := ℝ))
  obtain ⟨w,hw⟩ := sΨ !₂[0,1]
  obtain ⟨v,hv⟩ := sur w
  have z : fderiv ℝ Ψ (f q) (fderiv ℝ f q v) 1 = 0 :=
    congrArg (fun L : E 3 →L[ℝ] ℝ => L v) e
  rw [hv,hw] at z
  exact one_ne_zero (α := ℝ) z

private theorem perturb (i : Fin 3) (hp : p i = 0) (s : Set (E 3)) (hs : s ∈ 𝓝 p) :
    ∃ q ∈ s, q i ≠ 0 := by
  let v : E 3 := !₂[1,1,1]
  have hv : v i = 1 := by fin_cases i <;> rfl
  have ht : Tendsto (fun t : ℝ => p + t • v) (𝓝[>] 0) (𝓝 p) := by
    have hc : Continuous (fun t : ℝ => p + t • v) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨t,hts,htp⟩ := ((ht.eventually (eventually_mem_set.mpr hs)).and
    self_mem_nhdsWithin).exists
  exact ⟨_,hts, by simp [hp, hv, ne_of_gt (show 0 < t from htp)]⟩

private theorem fixedCoord {M : Set (E 3)} {v : E 3} (h : v ∈ tangent M p)
    (i : Fin 3) (hm : ∀ x ∈ M, x i = 0) : v i = 0 := by
  obtain ⟨ε,γ,hε,_,hc,_,hd⟩ := h
  have he : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] fun t => γ t i := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht
    exact (hm _ (hc ht)).symm
  exact (((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (γ 0) i).comp_hasDerivAt 0 hd
    ).congr_of_eventuallyEq he).unique (hasDerivAt_const _ _)

private theorem straight {M : Set (E 3)} {v : E 3}
    (h : ∀ t : ℝ, p + t • v ∈ M) : v ∈ tangent M p := by
  refine ⟨1, fun t => p + t • v, zero_lt_one, by simp, fun t _ => h t, ?_, ?_⟩
  · exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  · simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p

theorem rank_on_levels : exampleType := by
  have g : zeroSet G = plane := by
    ext x
    change G x = 0 ↔ x 0 = 0
    exact ⟨fun e => congrArg (fun u : E 2 => u 0) e,
      fun h => eqTwo _ _ h (show x 0 * x 1 = 0 by rw [h, zero_mul])⟩
  have k : zeroSet H = axis := by
    ext x
    change H x = 0 ↔ x 0 = 0 ∧ x 1 = 0
    constructor
    · intro e
      have h : x 1 ^ 2 = 0 := congrArg (fun u : E 2 => u 1) e
      exact ⟨congrArg (fun u : E 2 => u 0) e, by simpa using h⟩
    · rintro ⟨hx,hy⟩
      exact eqTwo _ _ hx (show x 1 ^ 2 = 0 by simp [hy])
  refine ⟨g,k,?_,?_⟩
  · rw [g]
    intro p hp
    change p 0 = 0 at hp
    have h := rowsG p
    rw [hp] at h
    refine ⟨obstruct h ?_, ?_⟩
    · intro s hs
      obtain ⟨q,hq,hx⟩ := perturb 0 hp s hs
      exact ⟨q,hq,(rowsG q).1,onto (rowsG q) hx⟩
    rw [(one h).2]
    ext v
    exact ⟨fun hv => fixedCoord hv 0 (fun _ e => e), fun hv =>
      straight fun t => by simp [plane, hp, show v 0 = 0 from hv]⟩
  · rw [k]
    intro p hp
    change p 0 = 0 ∧ p 1 = 0 at hp
    have h := rowsH p
    rw [hp.2, mul_zero] at h
    have ht : tangent axis p = axis := by
      ext v
      constructor
      · intro hv
        exact ⟨fixedCoord hv 0 (fun _ e => e.1), fixedCoord hv 1 (fun _ e => e.2)⟩
      · intro hv
        change v 0 = 0 ∧ v 1 = 0 at hv
        exact straight fun t => by simp [axis,hp,hv]
    refine ⟨obstruct h ?_,ht,?_⟩
    · intro s hs
      obtain ⟨q,hq,hy⟩ := perturb 1 hp.2 s hs
      exact ⟨q,hq,(rowsH q).1,onto (rowsH q) (mul_ne_zero two_ne_zero hy)⟩
    rw [ht,(one h).2]
    exact ⟨fun _ hv => hv.1, fun he =>
      one_ne_zero (α := ℝ) (he (show (!₂[0,1,0] : E 3) ∈ plane from rfl)).2⟩

end FourVolumeAnalysis.AN02.RankExample
