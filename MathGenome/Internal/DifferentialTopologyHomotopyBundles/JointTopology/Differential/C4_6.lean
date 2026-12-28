import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C4_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCuspDivision
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTimeFlow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace JointTopology.SurfaceGerm.Cusp
open Set Filter Topology ContDiff D13Unified
open Specs.D13Unified.Ch04.MaximalSolutionMap
open Specs.D13Unified.Ch01.SolutionConcepts
noncomputable section
open private xeq yeq from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCuspDivision

private structure Motion where
  F : ODE Plane
  reg : ContDiffOn ℝ ∞ (fun z : Space => F.eval z.1 z.2) F.domain
  axis : ∀ s, (s,0) ∈ F.domain
  zero : ∀ s, F.eval s 0 = 0

namespace Motion
variable (M : Motion)

private def run (s t : ℝ) (x : Plane) := solutionValueValue M.F t s x

private lemma lip : M.F.LocallyLipschitzInState :=
  M.F.locallyLipschitzInState_of_contDiffOn (M.reg.of_le (by simp))

private lemma fixed (s t : ℝ) :
    (t,s,(0 : Plane)) ∈ solutionDomainValue M.F ∧ M.run s t 0 = 0 := by
  let I : OpenTimeInterval := ⟨⟨univ, univ_nonempty, ordConnected_univ⟩, isOpen_univ⟩
  have h : classicalIVPOnValue M.F I (fun _ => 0) s 0 :=
    ⟨⟨contDiffOn_const, fun r _ => M.axis r, fun r _ => by
       rw [M.zero]; exact hasDerivAt_const _ _⟩, mem_univ _, rfl⟩
  obtain ⟨_,_,_,_,_,cover,_⟩ := ODE.canonical_solution M.F M.lip s 0 (M.axis s)
  obtain ⟨sub,eq⟩ := cover I _ h
  have ht : (t,s,(0 : Plane)) ∈ solutionDomainValue M.F :=
    ⟨M.axis s, sub (mem_univ _)⟩
  exact ⟨ht, (ODE.solutionValue_on_domain M.F M.lip t s 0 ht).1.trans (eq (mem_univ t))⟩

private lemma around (s t : ℝ) :
    ∀ᶠ x in 𝓝 (0 : Plane), (t,s,x) ∈ solutionDomainValue M.F ∧
      ContDiffAt ℝ ∞ (M.run s t) x := by
  let P : ParameterODE Plane ℝ := {
    domain := Prod.fst ⁻¹' M.F.domain
    isOpen_domain := M.F.isOpen_domain.preimage continuous_fst
    field := fun q => M.F.field ⟨q.val.1,q.property⟩
    continuous_field := M.F.continuous_field.comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _) }
  have hC : ContDiffOn ℝ ∞ (D13Unified.Ch06.C1Dependence.field P) P.domain := by
    exact M.reg.comp contDiffOn_fst (fun _ h => h)
  obtain ⟨ho,hr⟩ := D13Unified.Ch06.CkDependence.joint_smooth P hC
  let k := fun x : Plane => (t,((s,x),(0:ℝ)))
  have hk : ContDiff ℝ ∞ k := by unfold k; fun_prop
  have hz : k 0 ∈ parameterSolutionDomainValue P := (M.fixed s t).1
  filter_upwards [(ho.preimage hk.continuous).eventually_mem hz] with x hx
  exact ⟨hx, (hr.contDiffAt (ho.mem_nhds hx)).comp x hk.contDiffAt⟩

private lemma compare {s t : ℝ} {x : Plane} (hx : (s,x) ∈ M.F.domain)
    {I : OpenTimeInterval} {y : ℝ → Plane} (hy : classicalIVPOnValue M.F I y s x)
    (ht : t ∈ I.carrier) : M.run s t x = y t := by
  obtain ⟨_,_,_,_,_,cover,_⟩ := ODE.canonical_solution M.F M.lip s x hx
  obtain ⟨sub,eq⟩ := cover I y hy
  exact (ODE.solutionValue_on_domain M.F M.lip t s x ⟨hx,sub ht⟩).1.trans (eq ht)

private lemma reverseRun (s t : ℝ) :
    ∀ᶠ x in 𝓝 (0 : Plane), M.run t s (M.run s t x) = x := by
  filter_upwards [M.around s t] with x h
  obtain ⟨sol,hs,hx⟩ := ODE.solutionValue_ivp M.F M.lip s x h.1.1
  exact (M.compare (sol.2.1 t h.1.2) ⟨sol,h.1.2,rfl⟩ hs).trans hx

private lemma change (s t : ℝ) : LocalChange (M.run s t) 0 0 :=
  ⟨(M.fixed s t).2, (M.around s t).mono fun _ h => h.2, M.run t s,
    (M.around t s).mono fun _ h => h.2, M.reverseRun s t, M.reverseRun t s⟩

end Motion

private lemma realizeField (V : Space → Plane) (P : Space → Prop)
    (hz : ∀ s, V (s,0) = 0)
    (h : ∀ s : ℝ, ∀ᶠ q in 𝓝 ((s,0) : Space), ContDiffAt ℝ ∞ V q ∧ P q) :
    ∃ M : Motion, ∀ q ∈ M.F.domain, M.F.eval q.1 q.2 = V q ∧ P q := by
  let U := interior {q | ContDiffAt ℝ ∞ V q ∧ P q}
  have hs : ∀ q ∈ U, ContDiffAt ℝ ∞ V q ∧ P q := fun q hq => @interior_subset Space _ {p | ContDiffAt ℝ ∞ V p ∧ P p} q hq
  have hr : ContDiffOn ℝ ∞ V U := fun q hq => (hs q hq).1.contDiffWithinAt
  let F : ODE Plane := {
    domain := U
    isOpen_domain := isOpen_interior
    field := fun q => V q.val
    continuous_field := continuousOn_iff_continuous_domRestrict.mp hr.continuousOn }
  have he (q : Space) (hq : q ∈ U) : F.eval q.1 q.2 = V q := by
    rw [ODE.eval, dite_eq_left (show (q.1,q.2) ∈ F.domain from hq)]
  have ha (s : ℝ) : (s,0) ∈ U := mem_interior_iff_mem_nhds.mpr (h s)
  exact ⟨⟨F, hr.congr he, ha, fun s => (he _ (ha s)).trans (hz s)⟩,
    fun q hq => ⟨he q hq,(hs q hq).2⟩⟩

private def Carries (H V W : Space → Plane) (q : Space) : Prop :=
  ∀ y : ℝ → Plane, y q.1 = q.2 → HasDerivAt y (V q) q.1 →
    HasDerivAt (fun r => H (r,y r)) (W (q.1,H q)) q.1

private lemma transport (H V W : Space → Plane)
    (h0 : ∀ s, H (s,0) = 0) (v0 : ∀ s, V (s,0) = 0) (w0 : ∀ s, W (s,0) = 0)
    (hw : ∀ s, SmoothNear W (s,0))
    (hh : ∀ s : ℝ, ∀ᶠ q in 𝓝 ((s,0) : Space),
      ContDiffAt ℝ ∞ V q ∧ ContDiffAt ℝ ∞ H q ∧ Carries H V W q) :
    RightLeft (fun x => H (1,x)) 0 (fun x => H (0,x)) 0 := by
  obtain ⟨N,hN⟩ := realizeField W (fun _ => True) w0
    (fun s => (hw s).mono fun _ h => ⟨h,trivial⟩)
  obtain ⟨M,hM⟩ := realizeField V (fun q => ContDiffAt ℝ ∞ H q ∧
    Carries H V W q ∧ (q.1,H q) ∈ N.F.domain) v0 (by
      intro s
      have hc : ContinuousAt (fun q : Space => (q.1,H q)) (s,0) :=
        continuousAt_fst.prodMk (hh s).self_of_nhds.2.1.continuousAt
      have hm : (s,H (s,0)) ∈ N.F.domain := by rw [h0]; exact N.axis s
      filter_upwards [hh s, hc.eventually (N.F.isOpen_domain.eventually_mem hm)] with q h hq
      exact ⟨h.1,h.2.1,h.2.2,hq⟩)
  refine ⟨M.run 1 0, N.run 1 0, M.change 1 0, ?_, ?_⟩
  · simp only [h0]; exact N.change 1 0
  filter_upwards [M.around 1 0] with x hx
  let I := maximalIntervalValue M.F 1 x
  let y := fun t => M.run 1 t x
  have hy : classicalIVPOnValue M.F I y 1 x := ODE.solutionValue_ivp M.F M.lip 1 x hx.1.1
  have hq (t) (ht : t ∈ I.carrier) := hM (t,y t) (hy.1.2.1 t ht)
  have inN (t) (ht : t ∈ I.carrier) : (t,H (t,y t)) ∈ N.F.domain :=
    (hq t ht).2.2.2
  refine N.compare (s := 1) (x := H (1,x)) (I := I) (y := fun t => H (t,y t))
    (by simpa only [hy.2.2] using inN 1 hy.2.1) ⟨⟨?_,inN,?_⟩,hy.2.1,by simp only [hy.2.2]⟩ hx.1.2
  · intro t ht
    exact ((hq t ht).2.1.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contDiffWithinAt.comp t
      (contDiffWithinAt_id.prodMk (hy.1.1 t ht)) (mapsTo_univ _ _)
  · intro t ht
    rw [(hN _ (inN t ht)).1]
    apply (hq t ht).2.2.1 y rfl
    rw [← (hq t ht).1]
    exact hy.1.2.2 t ht

open Real (smoothTransition)
private abbrev θ := smoothTransition
private def Hgraph (g : Scalar) (q : Space) := GraphMap (path g (θ q.1)) q.2
private def sourceV (B : Scalar) (C : Space → ℝ) (q : Space) : Plane :=
  (-deriv θ q.1 * B (θ q.1,q.2.1), -deriv θ q.1 * C (θ q.1,q.2))
private def targetV (A B : Scalar) (q : Space) : Plane :=
  (-deriv θ q.1 * B (θ q.1,q.2.1), deriv θ q.1 * A (θ q.1,q.2.1))

private lemma carriesGraph (g A B : Scalar) (C : Space → ℝ) (t : ℝ) (p : Plane)
    (hg : ContDiffAt ℝ ∞ g p)
    (he : rem g p = A (θ t,p.1) + B (θ t,p.1) * X (path g (θ t)) p +
      C (θ t,p) * Y (path g (θ t)) p) :
    Carries (Hgraph g) (sourceV B C) (targetV A B) (t,p) := by
  intro y hy hd
  change y t = p at hy
  subst p
  have ht : HasDerivAt θ (deriv θ t) t :=
    (Real.smoothTransition.contDiffAt (n := ⊤) |>.differentiableAt (by simp)).hasDerivAt
  have hm : ContDiffAt ℝ ∞ model (y t) := by unfold model; fun_prop
  have hr := hg.sub hm
  have hp : ContDiffAt ℝ ∞ (path g (θ t)) (y t) :=
    hm.add (contDiffAt_const.mul hr)
  let D := fderiv ℝ (path g (θ t)) (y t)
  have dp : HasDerivAt (fun r => path g (θ t) (y r)) (D (sourceV B C (t,y t))) t :=
    (hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd
  have dr : DifferentiableAt ℝ (fun r => rem g (y r)) t :=
    (hr.differentiableAt (by simp)).comp t hd.differentiableAt
  have ds := dp.add ((ht.sub_const (θ t)).mul dr.hasDerivAt)
  have de : (fun r => path g (θ t) (y r) + (θ r - θ t) * rem g (y r)) =
      fun r => path g (θ r) (y r) := by
    funext r
    unfold path
    ring
  change HasDerivAt (fun r => path g (θ t) (y r) + (θ r - θ t) * rem g (y r)) _ t at ds
  rw [de] at ds
  have df : HasDerivAt (fun r => (y r).1) (sourceV B C (t,y t)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have dxy (v : Plane) : D v = v.1 * X (path g (θ t)) (y t) +
      v.2 * Y (path g (θ t)) (y t) := by
    rw [xeq hp, yeq hp]
    change D v = v.1 * D (1,0) + v.2 * D (0,1)
    conv_lhs => rw [show v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) by ext <;> simp]
    simp only [map_add,map_smul,smul_eq_mul]
  have ee : (sourceV B C (t,y t)).1 = (targetV A B (t,Hgraph g (t,y t))).1 := rfl
  rw [ee] at df
  apply df.prodMk
  convert ds using 1
  rw [dxy, he]
  simp only [sourceV,Hgraph,GraphMap]
  ring

private lemma normalizedCusp (g : Scalar) (hg : Normal g) :
    IsCusp (GraphMap g) 0 := by
  obtain ⟨_,_,_,_,_,_,A,B,C,_,_,hi⟩ := division g hg
  have h (s : ℝ) := hi (θ s)
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have ht : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
  have hd : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.mp ht).2
  have hk : ContDiff ℝ ∞ (fun q : Space => (θ q.1,q.2.1)) :=
    (ht.comp contDiff_fst).prodMk contDiff_snd.fst
  have hl : ContDiff ℝ ∞ (fun q : Space => (θ q.1,q.2)) :=
    (ht.comp contDiff_fst).prodMk contDiff_snd
  have e1 : (fun x => Hgraph g (1,x)) = GraphMap g := by
    funext x
    simp [Hgraph,GraphMap,path,rem,θ,Real.smoothTransition.one]
  have e0 : (fun x => Hgraph g (0,x)) = GraphMap model := by
    funext x
    simp [Hgraph,GraphMap,path,θ,Real.smoothTransition.zero]
  change RightLeft (GraphMap g) 0 (GraphMap model) 0
  rw [← e1, ← e0]
  apply transport _ (sourceV B C) (targetV A B)
  · intro s
    simp [Hgraph,GraphMap,path,rem,model,show g 0 = 0 from hg.2.1 0]
  · intro s
    obtain ⟨_,_,_,_,hb,hc,_⟩ := h s
    simp [sourceV,hb.1,hc]
  · intro s
    obtain ⟨_,_,_,ha,hb,_⟩ := h s
    simp [targetV,ha.1,hb.1]
  · intro s
    obtain ⟨ha,hb,_⟩ := h s
    have k := hk.continuous.tendsto (s,0)
    filter_upwards [k.eventually ha,k.eventually hb] with q a b
    have d := (hd.comp (contDiff_fst (F := Plane))).contDiffAt (x := q)
    exact (d.neg.mul (b.comp q hk.contDiffAt)).prodMk (d.mul (a.comp q hk.contDiffAt))
  · intro s
    obtain ⟨_,hb,hc,_,_,_,he⟩ := h s
    have k := hk.continuous.tendsto (s,0)
    have l := hl.continuous.tendsto (s,0)
    filter_upwards [k.eventually hb,l.eventually hc,l.eventually he,
      (continuous_snd.tendsto ((s,0) : Space)).eventually hg.1] with q b c e a
    have d := (hd.comp (contDiff_fst (F := Plane))).contDiffAt (x := q)
    refine ⟨(d.neg.mul (b.comp q hk.contDiffAt)).prodMk (d.neg.mul (c.comp q hl.contDiffAt)),
      ?_, carriesGraph g A B C q.1 q.2 a e⟩
    have m : ContDiffAt ℝ ∞ (fun z : Space => model z.2) q := by unfold model; fun_prop
    exact contDiffAt_snd.fst.prodMk (m.add ((ht.comp contDiff_fst).contDiffAt.mul
      ((a.comp q contDiffAt_snd).sub m)))

private lemma composeChanges {a b : Plane → Plane} {p q r : Plane}
    (ha : LocalChange a p q) (hb : LocalChange b q r) :
    LocalChange (b ∘ a) p r := by
  obtain ⟨rfl,sa,c,sc,ca,ac⟩ := ha
  obtain ⟨rfl,sb,d,sd,db,bd⟩ := hb
  have ta := sa.self_of_nhds.continuousAt.tendsto
  have td := sd.self_of_nhds.continuousAt.tendsto
  rw [db.self_of_nhds] at td
  refine ⟨rfl, ?_, c ∘ d, ?_, ?_, ?_⟩
  · filter_upwards [sa,ta.eventually sb] with x h k
    exact k.comp x h
  · filter_upwards [sd,td.eventually sc] with x h k
    exact k.comp x h
  · filter_upwards [ca,ta.eventually db] with x h k
    simp only [Function.comp_apply,k,h]
  · filter_upwards [bd,td.eventually ac] with x h k
    simp only [Function.comp_apply,k,h]

theorem cuspNormalForm : Contracts.cuspNormalForm := by
  intro g _ hg
  obtain ⟨h,hn,a,b,ha,hb,he⟩ := normalize g hg
  obtain ⟨c,d,hc,hd,hf⟩ := normalizedCusp h hn
  refine ⟨c ∘ a,d ∘ b,composeChanges ha hc,composeChanges hb hd,?_⟩
  have ta := ha.2.1.self_of_nhds.continuousAt.tendsto
  rw [ha.1] at ta
  filter_upwards [he,ta.eventually hf] with x h₁ h₂
  exact (congrArg d h₁).trans h₂

end
end JointTopology.SurfaceGerm.Cusp
