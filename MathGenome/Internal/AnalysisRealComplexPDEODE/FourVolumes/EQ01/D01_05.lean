import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D01_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.ImplicitAnalytic
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.MixedGerm

noncomputable section
open Filter Topology MvPowerSeries FourVolumes.EQ01.Series.Spec
open FourVolumes.EQ01.GermTransfer FourVolumes.EQ01.MixedReduction
open FourVolumes.EQ01.FirstRecurrence
open scoped Classical
namespace FourVolumes.EQ01.D01_05
open Spec
variable {d N : ℕ} {q : Fin N → ℕ} {x : Fin d → ℝ}
  {g : MixedData d q ℝ} {u : ST d → Values N}

private lemma initial (hg : ∀ j l, AnalyticAt ℝ (g j l) x) (h : DataAt q x g u) :
    lower q u (center x) = arguments 0 x (mixedInitial q g x) := by
  funext k
  cases k with
  | inl i => rfl
  | inr r =>
    let f := fun w => u w r.1
    let l := r.2.val.1
    have hf : AnalyticAt ℝ f (center x) := D01_03.compAna h.1 _
    have hn := MixedGerm.normal (x := x) hf l.val
    have tr := (MixedGerm.traceIff hn.1 (hg r.1 l)).mp (h.2.mono fun y hy => hy r.1 l)
    rw [hn.2] at tr
    change mixedPartial (jetIndex r) f (MixedGerm.pt x) = _
    rw [← coeffTaylorZero (MixedGerm.pt x) (mixedPartial (jetIndex r) f),
      MixedGerm.jetTaylor (x := x) hf, jetEq, ← MixedGerm.constSlice,
      traceSpatial (hg r.1 l) tr _, coeffTaylorZero]
    rfl

private lemma lowerCont (h : AnalyticAt ℝ u (center x)) :
    ContinuousAt (lower q u) (center x) := by
  apply continuousAt_pi.mpr
  rintro (i|r)
  · cases i <;> exact (continuous_apply _).continuousAt
  · exact (analyticFold (D01_03.compAna h r.1) (jetIndex r).toMultiset.toList).continuousAt

private lemma topCont (h : AnalyticAt ℝ u (center x)) :
    ContinuousAt (top q u) (center x) := by
  apply continuousAt_pi.mpr
  intro i
  exact (MixedGerm.normal (x := x) (D01_03.compAna h i) (q i)).1.continuousAt

theorem elimination : eliminationType := by
  intro d N q x g G b hq hg a hG hr hi
  obtain ⟨F,hF,ha,hz,hiff⟩ := ImplicitAnalytic.branch G a b hG hr hi
  obtain ⟨u,hu,uniq⟩ := MixedGerm.mixedGerm q x F g ⟨hq,hg,ha⟩
  have data : DataAt q x g u := ⟨hu.1,hu.2.1⟩
  have eu : lower q u (center x) = a := initial hg data
  have eq : top q u =ᶠ[𝓝 (center x)] F ∘ lower q u :=
    hu.2.2.mono fun _ hy => funext hy
  have lim : Tendsto (lower q u) (𝓝 (center x)) (𝓝 a) :=
    eu ▸ (lowerCont (q := q) data.1).tendsto
  refine ⟨u, ⟨data, eq.eq_of_nhds.trans ((congrArg F eu).trans hF), ?_⟩, ?_⟩
  · filter_upwards [eq, lim.eventually hz] with y ey hy
    rw [ey]
    exact hy
  · rintro v ⟨dv,ev,hv⟩
    have ez : lower q v (center x) = a := initial hg dv
    have lv : Tendsto (fun y => (lower q v y, top q v y)) (𝓝 (center x)) (𝓝 (a,b)) := by
      rw [← ez, ← ev]
      exact (lowerCont (q := q) dv.1).tendsto.prodMk_nhds (topCont (q := q) dv.1).tendsto
    apply uniq v
    refine ⟨dv.1,dv.2,?_⟩
    filter_upwards [lv.eventually hiff,hv] with y hy gy
    exact fun i => congrFun (hy.mp gy).symm i

theorem roots : rootsType := by
  intro d x
  let T : ST d →L[ℝ] ℝ := ContinuousLinearMap.proj none
  have dp (z : ST d) : partialAt none T z = 1 := by
    rw [partialAt, T.hasFDerivAt.fderiv]
    simp [T]
  have dm (z : ST d) : partialAt none (⇑(-T)) z = -1 := by
    rw [partialAt, (-T).hasFDerivAt.fderiv, neg_apply]
    simp [T]
  refine ⟨T,⇑(-T),?_,dp _,dm _,?_⟩
  · intro w hw
    rcases Set.mem_insert_iff.mp hw with e|e
    · subst w
      exact ⟨T.analyticAt _,fun _ => rfl,fun z => by rw [dp,one_pow]⟩
    · have e' : w = ⇑(-T) := e
      subst w
      exact ⟨(-T).analyticAt _,fun y => neg_zero,fun z => by rw [dm]; norm_num⟩
  · intro e
    have k := (partialCongr e none).eq_of_nhds
    rw [dp,dm] at k
    norm_num at k

theorem singular : singularType := by
  constructor
  · let A : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let B : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    let L := (A-B).prod (B-A)
    intro p
    change ¬ (fderiv ℝ (⇑L) p).IsInvertible
    rw [L.hasFDerivAt.fderiv]
    rintro ⟨e,he⟩
    have k : e (1,1) = e (0,0) := by
      change (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) _ = (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) _
      rw [he]
      change ((1:ℝ)-1,(1:ℝ)-1) = (0-0,0-0)
      simp
    simpa using e.injective k
  · intro d x w hw h0
    let T : ST d →L[ℝ] ℝ := ContinuousLinearMap.proj none
    exact ⟨hw.comp (f := ⇑T) (x := center x) (T.analyticAt (center x)),fun _ => h0,fun z => by simp [coupling]⟩

end FourVolumes.EQ01.D01_05
