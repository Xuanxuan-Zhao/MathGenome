import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C01_PUNCTURE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_FIGURE
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real

open Set Metric Filter
open scoped Topology
namespace FourVolumes.AN05

private lemma fillProduct {m : ℕ} [Nonempty (Fin m)] {R : ℝ} (hR : 0 < R)
    {f : Cn m × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 R \ {0})) :
    ∃ g : Cn m × ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧
      EqOn g f (ball 0 R \ {0}) := by
  let U := ball (0 : Cn m) R
  let V := U \ {0}
  let B := ball (0 : ℂ) R
  have he : ball (0 : Cn m × ℂ) R = U ×ˢ B := (ball_prod_same _ _ _).symm
  rw [he] at hf ⊢
  have hu : IsDomain U := ⟨isOpen_ball,
    (convex_ball _ _).isConnected ⟨0, mem_ball_self hR⟩⟩
  have hv : IsOpen V := hu.1.sdiff isClosed_singleton
  have sub : V ⊆ U := sdiff_subset
  have ne : V.Nonempty := by
    obtain ⟨x,hx⟩ := exists_norm_eq (Cn m) (half_pos hR).le
    exact ⟨x, mem_ball.mpr (by rw [dist_zero_right, hx]; exact half_lt_self hR),
      show x ≠ 0 from norm_pos_iff.mp (hx.symm ▸ half_pos hR : 0 < ‖x‖)⟩
  obtain ⟨g,dg,eg,_⟩ := hartogsFigure (f := f) hu sub ne hv (half_pos hR)
    (half_lt_self hR) (hf.mono (by
      rintro ⟨x,w⟩ (⟨hx,hw⟩ | ⟨hx,hw⟩)
      · exact ⟨⟨hx, mem_ball.mpr (by rw [dist_zero_right]; exact hw.2)⟩,
          fun h => norm_pos_iff.mp ((half_pos hR).trans hw.1) (congrArg Prod.snd h)⟩
      · exact ⟨⟨hx.1,hw⟩, fun h => hx.2 (congrArg Prod.fst h)⟩))
  refine ⟨g,dg,?_⟩
  rintro ⟨x,w⟩ ⟨⟨hx,hw⟩,hn⟩
  by_cases hz : w = 0
  · exact eg (Or.inr ⟨⟨hx, fun h => hn (Prod.ext h hz)⟩,hw⟩)
  have ds := (differentiable_id (𝕜 := ℂ) (E := Cn m)).prodMk (differentiable_const w)
  have hg : HolomorphicOn (fun z => g (z,w)) U :=
    (holomorphicIff hu.1).mpr (dg.comp ds.differentiableOn (fun _ h => ⟨h,hw⟩))
  have hf' : HolomorphicOn (fun z => f (z,w)) U :=
    (holomorphicIff hu.1).mpr (hf.comp ds.differentiableOn
      (fun _ h => ⟨⟨h,hw⟩, fun e => hz (congrArg Prod.snd e)⟩))
  exact identityOnDomain hu.1 hu.2 hg hf' hv ne sub (fun _ h => eg (Or.inr ⟨h,hw⟩)) hx

/-- An isolated singularity in at least two complex dimensions is removable. -/
theorem isolatedPuncture :
  ∀ {n : ℕ} {D : Set (Cn n)} {a : Cn n} {f : Cn n → ℂ},
    2 ≤ n → IsOpen D → a ∈ D → HolomorphicOn f (D \ {a}) →
    ∃ g : Cn n → ℂ, HolomorphicOn g D ∧ Set.EqOn g f (D \ {a}) := by
  intro n D a f hn hD ha hf
  let m := n - 1
  haveI : Nonempty (Fin m) := ⟨⟨0, by dsimp [m]; omega⟩⟩
  let e : Cn n ≃L[ℂ] (Cn m × ℂ) :=
    (LinearEquiv.ofFinrankEq (R := ℂ) (Cn n) (Cn m × ℂ) (by
      simp [Cn, Module.finrank_prod, Module.finrank_pi, m]
      omega)).toContinuousLinearEquiv
  let u := fun x => e (x - a)
  let v := fun y => e.symm y + a
  have du : Differentiable ℂ u := e.differentiable.comp
    (differentiable_id.sub (differentiable_const a))
  have dv : Differentiable ℂ v := e.symm.differentiable.add (differentiable_const a)
  have ua : u a = 0 := by simp [u]
  have vu (x) : v (u x) = x := by simp [v,u]
  have uv (y) : u (v y) = y := by simp [v,u]
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp
    ((hD.preimage dv.continuous).mem_nhds (show 0 ∈ v ⁻¹' D by simpa [v] using ha))
  have ho := hD.sdiff (isClosed_singleton (x := a))
  have df := (holomorphicIff ho).mp hf
  have maps : MapsTo v (ball 0 R \ {0}) (D \ {a}) := by
    intro y hy
    refine ⟨hsub hy.1, fun h => hy.2 ?_⟩
    exact (uv y).symm.trans ((congrArg u (show v y = a from h)).trans ua)
  obtain ⟨g,dg,eg⟩ := fillProduct hR (df.comp dv.differentiableOn maps)
  let F := fun x => if x = a then g (u x) else f x
  have eq : EqOn F f (D \ {a}) := fun x hx => if_neg hx.2
  refine ⟨F, (holomorphicIff hD).mpr ?_, eq⟩
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  by_cases h : x = a
  · subst x
    have hb : u a ∈ ball 0 R := ua.symm ▸ mem_ball_self hR
    apply ((dg.differentiableAt (isOpen_ball.mem_nhds hb)).comp a (du a)).congr_of_eventuallyEq
    filter_upwards [(isOpen_ball.preimage du.continuous).mem_nhds hb] with y hy
    change F y = g (u y)
    by_cases hy' : y = a
    · exact if_pos hy'
    have hn' : u y ≠ 0 := fun h0 => hy' (by
      rw [← vu y, h0]; simp [v])
    rw [show F y = f y from if_neg hy', eg (show u y ∈ ball 0 R \ {0} from ⟨hy,hn'⟩),
      Function.comp_apply, vu]
  · have nh := ho.mem_nhds (show x ∈ D \ {a} from ⟨hx,h⟩)
    exact (df.differentiableAt nh).congr_of_eventuallyEq (eq.eventuallyEq_of_mem nh)

end FourVolumes.AN05
