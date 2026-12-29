import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C05_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Trap
import Batteries.Tactic.OpenPrivate

open Set Metric Filter
open scoped Topology
namespace FourVolumes.EQ02.C05_03
open private decrease from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Trap
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E} {f : E → E} {R : ℝ} {V : E → ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma domain (ho : IsOpen Ω) :
    RelativelyOpenDomain (Ici 0) (Ici 0 ×ˢ Ω) := by
  refine ⟨fun z hz => ⟨hz.1, trivial⟩, fun z hz => ?_⟩
  exact mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt.preimage_mem_nhds (ho.mem_nhds hz.2))))
    (fun _ h => ⟨h.1.1, h.2⟩)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma fieldCont (hf : ContinuousOn f Ω) :
    ContinuousOn (Function.uncurry (fun _ : ℝ => f)) (Ici 0 ×ˢ Ω) :=
  hf.comp continuous_snd.continuousOn (fun _ h => h.2)

private lemma along (hv : ContDiffOn ℝ 1 V (ball 0 R))
    {I : Set ℝ} {x : ℝ → E} (hx : ClassicalSolution (Ici 0 ×ˢ Ω) (fun _ => f) I x)
    {t : ℝ} (ht : t ∈ I) (hb : ‖x t‖ < R) :
    HasDerivWithinAt (fun u => V (x u)) (LyapunovDerivative V f (x t)) I t := by
  have h : x t ∈ ball (0 : E) R := by simpa using hb
  exact ((hv.differentiableOn one_ne_zero _ h).differentiableAt
    (isOpen_ball.mem_nhds h)).hasFDerivAt.comp_hasDerivWithinAt t (hx.2.2.2.2 t ht)

theorem stable : Types.stable.{u} := by
  intro E _ _ _ Ω f R ho hf hz hR hΩ V hv hp hd
  apply Trap.uniformTrap (domain ho) (fieldCont hf) hR (prod_mono Subset.rfl hΩ)
    (fun _ _ => hz) (fun _ => V) V V hv.continuousOn hp hv.continuousOn hp
    (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩)
  intro I x hx s si t ti st pre
  apply decrease (g := fun u => V (x u)) st
  intro u hu
  have sub := hx.1.1.out si ti
  exact ⟨_, (along hv hx (sub hu) (pre u hu)).mono sub, hd _ (by simpa using pre u hu)⟩

theorem exponential : Types.exponential.{u} := by
  intro E _ _ _ Ω f R c₁ c₂ c₃ ho hf hz hR hΩ V hv h₁ h₂ h₃ hb hd
  apply Trap.quadraticTrap (domain ho) (fieldCont hf) hR (prod_mono Subset.rfl hΩ)
    (fun _ _ => hz) (fun _ => V) h₁ h₂ h₃ (fun _ _ x h => hb x (by simpa using h))
  intro I x hx t ht h
  exact ⟨_, along hv hx ht h, hd _ (by simpa using h)⟩

theorem asymptoticallyStable : Types.asymptoticallyStable.{u} := by
  intro E _ _ _ Ω f R ho hf hz hR hΩ V hv hp hd s hs
  have stab := stable ho hf hz hR hΩ V hv hp (by
    intro x hx
    by_cases h : x = 0
    · simp [h, LyapunovDerivative, hz]
    exact (hd x hx h).le)
  refine ⟨⟨hs, ?_⟩, hs, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := stab ε hε
    exact ⟨δ, hδ, h s hs⟩
  obtain ⟨r, hr, trap⟩ := stab (R / 2) (half_pos hR)
  refine ⟨r, hr, ?_⟩
  intro I x hx si xs
  obtain ⟨all, inside⟩ := trap s hs I x hx si xs
  refine ⟨all, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, stay⟩ := stab ε hε
  have entry : ∃ t ≥ s, ‖x t‖ < δ := by
    by_contra! outside
    let K := closedBall (0 : E) (R / 2) \ ball 0 δ
    have hk : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
    have sub : K ⊆ ball 0 R := sdiff_subset.trans (closedBall_subset_ball (half_lt_self hR))
    have mem : ∀ t ≥ s, x t ∈ K := fun t ht =>
      ⟨by simpa using (inside t ht).le, by simpa using outside t ht⟩
    have cont : ContinuousOn (fun y => -LyapunovDerivative V f y) K :=
      (((hv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply
        (hf.mono hΩ)).mono sub).neg
    obtain ⟨m, hm, lower⟩ := hk.exists_forall_le' cont (a := 0) (by
      intro y hy
      exact neg_pos.mpr (hd y (sub hy) (fun e => hy.2 (e ▸ mem_ball_self hδ))))
    obtain ⟨y, hy, hymin⟩ := hk.exists_isMinOn ⟨x s, mem s le_rfl⟩ (hv.continuousOn.mono sub)
    obtain ⟨t, ht⟩ := exists_gt (max s ((V (x s) + m * s - V y) / m))
    have st := (max_lt_iff.mp ht).1.le
    have big := (div_lt_iff₀ hm).mp (max_lt_iff.mp ht).2
    have drop : V (x t) + m * t ≤ V (x s) + m * s := by
      apply decrease (g := fun u => V (x u) + m * u) st
      intro u hu
      have dh := along hv hx.1 (all hu.1) ((inside u hu.1).trans (half_lt_self hR))
      refine ⟨_, (dh.mono (hx.1.1.1.out si (all st))).add
        (((hasDerivAt_id' u).const_mul m).hasDerivWithinAt), ?_⟩
      have h : m ≤ -LyapunovDerivative V f (x u) := lower _ (mem u hu.1)
      linarith
    have small : V y ≤ V (x t) := hymin (mem t st)
    linarith
  obtain ⟨a, ha, xa⟩ := entry
  filter_upwards [eventually_ge_atTop a] with t ht
  simpa using (stay a (hs.trans ha) I x hx (all ha) xa).2 t ht

end FourVolumes.EQ02.C05_03
