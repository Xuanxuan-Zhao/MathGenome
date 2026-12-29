import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C03_12
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.TopologicalFlow
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ConservationTest
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
open Set Filter Topology D13Unified
namespace FourVolumes.EQ02.Crossings
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
open private translate from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.TopologicalFlow

private theorem scalar_inv (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) : L.IsInvertible := by
  refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ (L 1) h).toContinuousLinearEquiv, ?_⟩
  apply ContinuousLinearMap.ext
  intro t
  change L 1 * t = L t
  simpa [mul_comm] using (L.map_smul t 1).symm

theorem integral : CrossingTypes.integral.{u,v} := by
  intro E _ _ _ V _ _ _ D f H ho hf hu hH
  rw [conservation_iff ho hf hu hH]
  refine ⟨fun h I x hx => h I x hx.1, ?_⟩
  intro h I x hx s hs t ht
  obtain ⟨J,y,hy,e,_⟩ := hx.exists_maximal_extension (isOpen_univ.prod ho)
    (hf.comp continuousOn_snd (fun _ hp => hp.2))
  rw [← e.2 hs, ← e.2 ht]
  exact h J y hy s (e.1 hs) t (e.1 ht)

private theorem based (F : AutonomousODE E) (hu : TwoSidedLocalUniqueness F.toODE.domain F.toODE.eval)
    {I : Set ℝ} {x : ℝ → E} (h : MaximalClassicalSolution F.toODE.domain F.toODE.eval I x)
    {a : ℝ} (ha : a ∈ I) :
    SameCurve {t | a+t ∈ I} (fun t => x (a+t)) (autonomousInterval F (x a))
      (F.toODE.solutionCurve 0 (x a)) := by
  have c := Canonical.canonical F.toODE 0 (x a) hu (h.1.2.1 a ha)
  have fw := c.2.2.2.2.2.1 _ _ ⟨translate F h a, by simpa using ha, by simp⟩
  have d := Canonical.canonical F.toODE a (x a) hu (h.1.2.1 a ha)
  have bw := d.2.2.2.2.2.1 _ _ ⟨translate F c.1 (-a),
    by simpa using c.2.1.1, by simpa using c.2.1.2⟩
  refine ⟨Subset.antisymm fw.1 ?_,fw.2.symm⟩
  intro t ht
  change a+t ∈ I
  rw [← (d.2.2.2.2.2.2.1 _ _ h ⟨ha,rfl⟩).1]
  apply bw.1
  change -a+(a+t) ∈ autonomousInterval F (x a)
  simpa using ht

theorem orbits : CrossingTypes.orbits.{u} := by
  intro E _ _ _ F hu I x J y hx hy a ha b hb e
  have p := based F hu hx ha
  have q := based F hu hy hb
  rw [e] at p
  refine ⟨p.1.trans q.1.symm, fun t ht => (p.2 ht).trans (q.2 ?_).symm⟩
  rw [q.1, ← p.1]
  exact ht

private theorem branch {k : WithTop ℕ∞} (hk : k ≠ 0) {G : E × ℝ → ℝ} {x : E} {T : ℝ}
    (h : ∀ᶠ p in 𝓝 (x,T), ContDiffAt ℝ k G p)
    (zero : G (x,T) = 0) (ne : fderiv ℝ G (x,T) (0,1) ≠ 0)
    {Ω : Set (E × ℝ)} (ho : Ω ∈ 𝓝 (x,T)) :
    ∃ τ : E → ℝ, τ x = T ∧
      (∃ U ∈ 𝓝 x, ∃ W ∈ 𝓝 T, ContDiffOn ℝ k τ U ∧
        ∀ y ∈ U, τ y ∈ W ∧ ∀ t ∈ W, (y,t) ∈ Ω ∧ (G (y,t) = 0 ↔ τ y = t)) ∧
      ∀ v, fderiv ℝ τ x v = -fderiv ℝ G (x,T) (v,0) / fderiv ℝ G (x,T) (0,1) := by
  let := FiniteDimensional.complete ℝ E
  have c := h.self_of_nhds
  let L := fderiv ℝ G (x,T) ∘L ContinuousLinearMap.inr ℝ E ℝ
  have i := scalar_inv L ne
  let τ := c.implicitFunction hk i
  have eq := c.eventually_apply_eq_iff_implicitFunction hk i
  rw [zero] at eq
  have nz := ((c.continuousAt_fderiv hk).clm_apply
    (continuousAt_const (y := ((0 : E),(1 : ℝ))))).eventually_ne ne
  obtain ⟨A,hA,B,hB,sub⟩ := mem_nhds_prod_iff.mp
    ((eq.and (h.and (nz.and (eventually_mem_set.mpr ho)))).eventually_nhds)
  have ht : Tendsto τ (𝓝 x) (𝓝 T) :=
    (c.hasStrictFDerivAt hk).tendsto_implicitFunctionOfProdDomain i
  refine ⟨τ,c.implicitFunction_apply_self hk i,⟨A ∩ τ ⁻¹' B, inter_mem hA (ht hB),B,hB,?_,?_⟩,?_⟩
  · intro y hy
    have loc := sub (show (y,τ y) ∈ A ×ˢ B from ⟨hy.1,hy.2⟩)
    have d := loc.self_of_nhds
    have cy := d.2.1
    have iy := scalar_inv (fderiv ℝ G (y,τ y) ∘L ContinuousLinearMap.inr ℝ E ℝ) d.2.2.1
    have ty := (cy.hasStrictFDerivAt hk).tendsto_implicitFunctionOfProdDomain iy
    apply ContDiffAt.contDiffWithinAt
    apply (cy.contDiffAt_implicitFunction hk iy).congr_of_eventuallyEq
    have g := cy.eventually_apply_implicitFunction hk iy
    rw [show G (y,τ y) = 0 from d.1.mpr rfl] at g
    filter_upwards [(tendsto_id.prodMk_nhds ty).eventually loc,g] with z hz gz
    exact hz.1.mp gz
  · intro y hy
    refine ⟨hy.2,fun t ht' => ?_⟩
    have d := (sub (show (y,t) ∈ A ×ˢ B from ⟨hy.1,ht'⟩)).self_of_nhds
    exact ⟨d.2.2.2,d.1⟩
  · intro v
    have der := (c.hasStrictFDerivAt_implicitFunction hk i).hasFDerivAt.fderiv
    change fderiv ℝ τ x = _ at der
    rw [der,eq_div_iff ne]
    let a := fderiv ℝ G (x,T) (v,0)
    change -(L.inverse a) * L 1 = -a
    rw [neg_mul, ← smul_eq_mul, ← L.map_smul, smul_eq_mul, mul_one, i.self_apply_inverse]

theorem openDomain (F : AutonomousODE E)
    (hu : TwoSidedLocalUniqueness F.toODE.domain F.toODE.eval) :
    IsOpen {p : E × ℝ | p.1 ∈ autonomousSurvivors F p.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x,T⟩ (hx : x ∈ autonomousSurvivors F T)
  have c := Canonical.autonomous_canonical F x hu hx.1
  have op := c.1.isOpen F.toODE.isOpen_domain F.toODE.continuousOn_eval
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx.2)
  let a := T-r/2
  let b := T+r/2
  have ha : a ∈ autonomousInterval F x := sub (by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]; dsimp [a]; constructor <;> linarith)
  have hb : b ∈ autonomousInterval F x := sub (by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]; dsimp [b]; constructor <;> linarith)
  have m (s : ℝ) (hs : s ∈ autonomousInterval F x) : autonomousSurvivors F s ∈ 𝓝 x :=
    (TopologicalFlow.flow F.toODE hu s 0).1.mem_nhds ⟨hx.1,hs⟩
  refine mem_nhds_prod_iff.mpr ⟨_,inter_mem (m a ha) (m b hb),Ioo a b,
    Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith),?_⟩
  rintro ⟨y,t⟩ ⟨⟨hy,hz⟩,ht⟩
  exact ⟨hy.1,(Canonical.autonomous_canonical F y hu hy.1).1.1.1.1.out hy.2 hz.2
    ⟨ht.1.le,ht.2.le⟩⟩

theorem crossing : CrossingTypes.crossing.{u} := by
  intro E _ _ _ F hu k hk S hS hφ x T hx z hz hn
  have kn := ne_of_gt (lt_of_lt_of_le zero_lt_one hk)
  let φ := fun p : E × ℝ => autonomousTimeMap F p.2 p.1
  let G := S ∘ φ
  let Ω := {p : E × ℝ | p.1 ∈ autonomousSurvivors F p.2}
  have op : IsOpen Ω := openDomain F hu
  have ho : Ω ∈ 𝓝 (x,T) := op.mem_nhds hx
  have maps : MapsTo φ Ω F.domain := fun p hp => (TopologicalFlow.shift F hu p.1 hp.1 p.2 hp.2).1
  have cg : ∀ᶠ p in 𝓝 (x,T), ContDiffAt ℝ k G p :=
    eventually_of_mem ho fun p hp => (hS.comp hφ maps).contDiffAt (op.mem_nhds hp)
  have d := (cg.self_of_nhds.differentiableAt kn).hasFDerivAt
  have ds := ((hS.contDiffAt (F.isOpen_domain.mem_nhds (maps (show (x,T) ∈ Ω from hx)))).differentiableAt kn).hasFDerivAt
  have c := Canonical.autonomous_canonical F x hu hx.1
  have m := (c.1.isOpen F.toODE.isOpen_domain F.toODE.continuousOn_eval).mem_nhds hx.2
  have dt : HasDerivAt (fun t => autonomousTimeMap F t x) (F.toODE.eval T z) T := by
    have e : (fun t => autonomousTimeMap F t x) =ᶠ[𝓝 T] F.toODE.solutionCurve 0 x :=
      eventually_of_mem m fun t ht => (c.2.2 t).2 ⟨hx.1,ht⟩
    have ez : z = F.toODE.solutionCurve 0 x T := e.self_of_nhds
    rw [ez]
    exact ((c.1.1.2.2.2.2 T hx.2).hasDerivAt m).congr_of_eventuallyEq e
  have time : fderiv ℝ G (x,T) (0,1) = fderiv ℝ S z (F.toODE.eval T z) :=
    (d.comp T (hasFDerivAt_prodMk_right x T)).hasDerivAt.unique (ds.comp_hasDerivAt T dt)
  obtain ⟨τ,hτ,loc,form⟩ := branch kn cg hz (time ▸ hn : fderiv ℝ G (x,T) (0,1) ≠ 0) ho
  refine ⟨τ,hτ,loc,fun v => ?_⟩
  have dx : DifferentiableAt ℝ (autonomousTimeMap F T) x :=
    ((hφ.contDiffAt ho).differentiableAt kn).comp (f := fun y => (y,T)) x (hasFDerivAt_prodMk_left x T).differentiableAt
  have left := d.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x T)
  have right := ds.comp x dx.hasFDerivAt
  have space := left.unique right
  have ev : fderiv ℝ G (x,T) (v,0) = fderiv ℝ S z (fderiv ℝ (autonomousTimeMap F T) x v) :=
    DFunLike.congr_fun space v
  rw [form,time,ev]

theorem rotation : CrossingTypes.rotation := by
  unfold CrossingTypes.rotation
  intro r x
  have velocity (t : ℝ) (p : ℝ × ℝ) :
      HasDerivAt (fun s => r s p) (-(r t p).2,(r t p).1) t := by
    have a := Real.hasDerivAt_cos t
    have b := Real.hasDerivAt_sin t
    convert ((a.const_mul p.1).sub (b.const_mul p.2)).prodMk
      ((b.const_mul p.1).add (a.const_mul p.2)) using 1
    ext <;> dsimp [r] <;> ring
  refine ⟨by intro p; simp [r],velocity,Real.pi_pos,by linarith [Real.pi_pos],?_⟩
  intro T hT
  have hits : (r T x).2 = 0 ∧ (r T x).1 ≠ 0 := by
    rcases hT with h | h
    · rw [h]; simp [r,x]
    · rw [mem_singleton_iff.mp h]; simp [r,x]
  refine ⟨hits.1,hits.2,?_⟩
  let G := fun p : (ℝ × ℝ) × ℝ => (r p.2 p.1).2
  have cg : ContDiff ℝ (↑(⊤ : ℕ∞)) G := by unfold G r; fun_prop
  have kn : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have d := (cg.contDiffAt (x := (x,T))).differentiableAt kn
  have dt : fderiv ℝ G (x,T) (0,1) = (r T x).1 :=
    (d.hasFDerivAt.comp T (hasFDerivAt_prodMk_right x T)).hasDerivAt.unique
      (velocity T x).snd
  obtain ⟨τ,hτ,⟨U,hU,W,hW,c,h⟩,_⟩ := branch kn
    (show ∀ᶠ p in 𝓝 (x,T), ContDiffAt ℝ (↑(⊤ : ℕ∞)) G p from
      Eventually.of_forall fun _ => cg.contDiffAt)
    hits.1 (dt.trans_ne hits.2) (Ω := univ) univ_mem
  exact ⟨τ,hτ,U,hU,W,hW,c,fun y hy => ⟨(h y hy).1,fun t ht => ((h y hy).2 t ht).2⟩⟩

end FourVolumes.EQ02.Crossings
