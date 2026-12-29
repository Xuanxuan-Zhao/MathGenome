import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_GAUSS_BASES
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C02_GAUSS
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.LinearCombination

noncomputable section
open Complex Set Metric Topology Filter
namespace JointExpansions.AN14
namespace Frobenius

variable {a b c z : ℂ} {f g : ℂ → ℂ}

def jet (f : ℂ → ℂ) (z : ℂ) := (f z, deriv f z)

lemma jetODE (hz : z ∈ Slit.O) (hf : AnalyticAt ℂ f z)
    (e : gaussOperator a b c f z = 0) :
    HasDerivAt (jet f) (Slit.A ((a,b,c),z) (jet f z)) z := by
  have eq : Slit.A ((a,b,c),z) (jet f z) = (deriv f z,deriv (deriv f) z) := by
    ext <;> simp [Slit.A,jet]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff (Slit.den hz)]
    unfold gaussOperator at e
    linear_combination -e
  rw [eq]
  exact hf.differentiableAt.hasDerivAt.prodMk hf.deriv.differentiableAt.hasDerivAt

lemma coordinates (x y : ℂ) (h : wronskian f g z ≠ 0) :
    ∃! p : ℂ × ℂ, (x,y) = p.1 • jet f z + p.2 • jet g z := by
  refine ⟨((x * deriv g z - y * g z) / wronskian f g z,
    (f z * y - deriv f z * x) / wronskian f g z), ?_, ?_⟩
  · apply Prod.ext <;> simp only [jet,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul] <;> field_simp <;> unfold wronskian <;> ring
  rintro ⟨u,v⟩ he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  apply Prod.ext <;> simp [jet] <;> field_simp <;> unfold wronskian <;> ring

lemma basis {D : Set ℂ} {W : ℂ → ℂ} (ord : D ⊆ Slit.O)
    (h : ∀ z ∈ D, AnalyticAt ℂ f z ∧ gaussOperator a b c f z = 0 ∧
      AnalyticAt ℂ g z ∧ gaussOperator a b c g z = 0 ∧
      wronskian f g z = W z ∧ W z ≠ 0) : GaussBasisOn a b c D f g W := by
  refine ⟨h, ?_⟩
  intro U sub op con y hy ey
  obtain ⟨x,hx⟩ := con.nonempty
  obtain ⟨af,_,ag,_,e,n⟩ := h x (sub hx)
  obtain ⟨p,hp,hu⟩ := coordinates (y x) (deriv y x) (e.symm ▸ n : wronskian f g x ≠ 0)
  refine ⟨p, ?_, ?_⟩
  · have ca : ContinuousOn (fun z => Slit.A ((a,b,c),z)) U :=
      Slit.diffA.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ m => ⟨trivial,ord (sub m)⟩)
    have eq : EqOn (jet y) (fun z => p.1 • jet f z + p.2 • jet g z) U := by
      refine Linear.unique (Z := fun z => p.1 • jet f z + p.2 • jet g z) op con.isPreconnected ca hx
        (fun z hz => jetODE (ord (sub hz)) (hy z hz) (ey z hz)) ?_ hp
      intro z hz
      obtain ⟨i,j,k,l,_⟩ := h z (sub hz)
      rw [map_add,map_smul,map_smul]
      exact ((jetODE (ord (sub hz)) i j).const_smul p.1).add
        ((jetODE (ord (sub hz)) k l).const_smul p.2)
    exact fun z hz => congrArg Prod.fst (eq hz)
  intro q hq
  apply hu
  have he : y =ᶠ[𝓝 x] (fun z => q.1 * f z + q.2 * g z) :=
    (op.eventually_mem hx).mono fun _ hz => hq hz
  exact Prod.ext he.eq_of_nhds (he.deriv.eq_of_nhds.trans
    (((af.differentiableAt.hasDerivAt.const_mul q.1).add
      (ag.differentiableAt.hasDerivAt.const_mul q.2)).deriv))

lemma cut (hz : ‖z‖ < 1) : 1-z ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  rw [sub_re,one_re]
  exact sub_pos.mpr ((re_le_norm z).trans_lt hz)

lemma power_ne (z t : ℂ) : principalPower z t ≠ 0 := exp_ne_zero _

lemma dpow (t : ℂ) (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => principalPower w t) (principalPower z t * (1/z*t)) z :=
  (((hasDerivAt_id' z).clog hz).mul_const t).cexp

lemma shiftPower (c : ℂ) (hz : z ∈ slitPlane) :
    principalPower z (1-c) = z * principalPower z (-c) := by
  unfold principalPower
  rw [sub_eq_add_neg,mul_add,mul_one,exp_add,exp_log (slitPlane_ne_zero hz)]

/- Removing the factor z^(-c) gives a Wronskian regular at the origin. -/
def reduced (c : ℂ) (f g : ℂ → ℂ) (z : ℂ) :=
  z * wronskian f g z + (1-c) * (f z * g z)

lemma reduced_eq (hf : ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ f z ∧ gaussOperator a b c f z = 0)
    (hg : ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ g z ∧
      gaussOperator (a-c+1) (b-c+1) (2-c) g z = 0)
    (f0 : f 0 = 1) (g0 : g 0 = 1) (hz : ‖z‖ < 1) :
    reduced c f g z = (1-c) * principalPower (1-z) (c-a-b-1) := by
  let Q := fun w => reduced c f g w / principalPower (1-w) (c-a-b-1)
  have dq : ∀ w ∈ ball (0:ℂ) 1, HasDerivAt Q 0 w := by
    intro w hw
    have m : ‖w‖ < 1 := by simpa using hw
    obtain ⟨af,ef⟩ := hf w m
    obtain ⟨ag,eg⟩ := hg w m
    have df := af.differentiableAt.hasDerivAt
    have dg := ag.differentiableAt.hasDerivAt
    have dw := (df.mul ag.deriv.differentiableAt.hasDerivAt).sub
      (af.deriv.differentiableAt.hasDerivAt.mul dg)
    have dr := ((hasDerivAt_id' w).mul dw).add ((df.mul dg).const_mul (1-c))
    have dt := ((((hasDerivAt_id' w).const_sub 1).clog (cut m)).mul_const (c-a-b-1)).cexp
    have d := dr.div dt (exp_ne_zero _)
    apply d.congr_deriv
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
    apply div_eq_zero_iff.mpr
    left
    have ne := slitPlane_ne_zero (cut m)
    unfold gaussOperator at ef eg
    field_simp
    linear_combination exp (log (1-w) * (c-a-b-1)) * (f w * eg - g w * ef)
  have eq := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0:ℂ) 1).isPreconnected
    (fun w hw => (dq w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (dq w hw).deriv) (show z ∈ ball (0:ℂ) 1 by simpa)
    (mem_ball_self zero_lt_one)
  exact (div_eq_iff (power_ne _ _)).mp (show Q z = 1-c by
    rw [eq]; simp [Q,reduced,f0,g0,principalPower])

def shifted (c : ℂ) (g : ℂ → ℂ) (w : ℂ) := principalPower w (1-c) * g w

lemma shiftDeriv (c : ℂ) (m : z ∈ slitPlane) (ag : AnalyticAt ℂ g z) :
    HasDerivAt (shifted c g)
      (principalPower z (-c) * ((1-c)*g z + z*deriv g z)) z := by
  apply ((dpow (1-c) m).mul ag.differentiableAt.hasDerivAt).congr_deriv
  rw [shiftPower c m]
  have nz := slitPlane_ne_zero m
  field_simp

lemma shiftODE (m : z ∈ slitPlane) (ag : AnalyticAt ℂ g z)
    (eg : gaussOperator (a-c+1) (b-c+1) (2-c) g z = 0) :
    AnalyticAt ℂ (shifted c g) z ∧ gaussOperator a b c (shifted c g) z = 0 := by
  refine ⟨(((analyticAt_clog m).mul analyticAt_const).cexp).mul ag, ?_⟩
  have e : deriv (shifted c g) =ᶠ[𝓝 z]
      fun w => principalPower w (-c) * ((1-c)*g w + w*deriv g w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds m,ag.eventually_analyticAt] with w mw aw
    exact (shiftDeriv c mw aw).deriv
  have dd := (dpow (-c) m).mul ((ag.differentiableAt.hasDerivAt.const_mul (1-c)).add
    ((hasDerivAt_id' z).mul ag.deriv.differentiableAt.hasDerivAt))
  unfold gaussOperator at eg ⊢
  rw [e.deriv.eq_of_nhds,e.eq_of_nhds]
  erw [dd.deriv]
  simp only [Pi.add_apply,Pi.mul_apply,shifted,shiftPower c m]
  have nz := slitPlane_ne_zero m
  field_simp
  linear_combination z * principalPower z (-c) * eg

lemma atZero (hc : 1-c ≠ 0)
    (hf : ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ f z ∧ gaussOperator a b c f z = 0)
    (hg : ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ g z ∧
      gaussOperator (a-c+1) (b-c+1) (2-c) g z = 0)
    (f0 : f 0 = 1) (g0 : g 0 = 1) :
    GaussBasisOn a b c {z | ‖z‖ < 1 ∧ z ∈ slitPlane} f (shifted c g)
      (fun z => (1-c) * principalPower z (-c) * principalPower (1-z) (c-a-b-1)) := by
  apply basis
  · exact fun w h => ⟨slitPlane_ne_zero h.2, fun e =>
      slitPlane_ne_zero (cut h.1) (by rw [e,sub_self])⟩
  rintro w ⟨hw,m⟩
  obtain ⟨af,ef⟩ := hf w hw
  obtain ⟨ag,eg⟩ := hg w hw
  obtain ⟨as',es⟩ := shiftODE m ag eg
  refine ⟨af,ef,as',es,?_,mul_ne_zero (mul_ne_zero hc (power_ne _ _)) (power_ne _ _)⟩
  calc
    wronskian f (shifted c g) w = principalPower w (-c) * reduced c f g w := by
      unfold wronskian reduced
      rw [(shiftDeriv c m ag).deriv]
      simp only [shifted,shiftPower c m,wronskian]
      ring
    _ = _ := by rw [reduced_eq hf hg f0 g0 hw]; ring

def flipArg (f : ℂ → ℂ) (w : ℂ) := f (1-w)

lemma flipDeriv (h : AnalyticAt ℂ f (1-z)) :
    HasDerivAt (flipArg f) (-deriv f (1-z)) z := by
  apply (h.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id' z).const_sub 1)).congr_deriv
  simp

lemma flipODE (h : AnalyticAt ℂ f (1-z))
    (e : gaussOperator a b (1-(c-a-b)) f (1-z) = 0) :
    AnalyticAt ℂ (flipArg f) z ∧ gaussOperator a b c (flipArg f) z = 0 := by
  have an : AnalyticAt ℂ (fun w : ℂ => 1-w) z := analyticAt_const.sub analyticAt_id
  refine ⟨h.comp an,?_⟩
  have d : deriv (flipArg f) =ᶠ[𝓝 z] fun w => -deriv f (1-w) := by
    filter_upwards [an.continuousAt.tendsto.eventually h.eventually_analyticAt] with w hw
    exact (flipDeriv hw).deriv
  unfold gaussOperator at e ⊢
  rw [d.deriv.eq_of_nhds,d.eq_of_nhds]
  erw [(flipDeriv h.deriv).neg.deriv]
  unfold flipArg
  linear_combination e

lemma diskSol (a b : ℂ) (h : allowed c) (z : ℂ) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (gaussF a b c) z ∧ gaussOperator a b c (gaussF a b c) z = 0 :=
  gaussF_solution a b c h z (cut hz)

end Frobenius
open Frobenius

theorem gaussBasisZero : Specs.gaussBasisZero := by
  intro a b c hc
  have h : allowed c := by
    intro n
    simpa using hc (-(n : ℤ))
  have k : allowed (2-c) := by
    intro n e
    apply hc (2+n)
    push_cast
    linear_combination -e
  have ne : 1-c ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hc 1))
  exact atZero ne (diskSol a b h) (diskSol (a-c+1) (b-c+1) k)
    (gaussF_origin _ _ _ h).1 (gaussF_origin _ _ _ k).1

theorem gaussBasisOne : Specs.gaussBasisOne := by
  intro a b c d hd
  have h : allowed (1-d) := by
    intro n e
    apply hd (1+n)
    push_cast
    linear_combination -e
  have k : allowed (1+d) := by
    intro n e
    apply hd (-1-n)
    push_cast
    linear_combination e
  have ne : 1-(1-d) ≠ 0 := by simpa using hd 0
  let f := gaussF a b (1-d)
  let v := gaussF (c-a) (c-b) (1+d)
  let g := shifted (1-d) v
  have hv : ∀ w : ℂ, ‖w‖ < 1 → AnalyticAt ℂ v w ∧
      gaussOperator (a-(1-d)+1) (b-(1-d)+1) (2-(1-d)) v w = 0 := by
    intro w hw
    obtain ⟨an,e⟩ := diskSol (c-a) (c-b) k w hw
    refine ⟨an,?_⟩
    change gaussOperator (c-a) (c-b) (1+d) v w = 0 at e
    unfold gaussOperator at e ⊢
    dsimp [d] at e ⊢
    linear_combination e
  have base := atZero ne (diskSol a b h) hv
    (gaussF_origin _ _ _ h).1 (gaussF_origin _ _ _ k).1
  have eg : (fun z => principalPower (1-z) d * v (1-z)) = flipArg g := by
    funext z
    simp [flipArg,g,shifted]
  change GaussBasisOn a b c _ (flipArg f) (fun z => principalPower (1-z) d * v (1-z)) _
  rw [eg]
  apply basis
  · rintro z ⟨hz,m⟩
    have mz : z ∈ slitPlane := by simpa using cut hz
    exact ⟨slitPlane_ne_zero mz,fun e => slitPlane_ne_zero m (by rw [e,sub_self])⟩
  intro z hz
  obtain ⟨af,ef,ag,eg',ew,_⟩ := base.1 (1-z) hz
  obtain ⟨af',ef'⟩ := flipODE (c := c) (a := a) (b := b) af ef
  obtain ⟨ag',eg''⟩ := flipODE (c := c) (a := a) (b := b) ag eg'
  have nd : d ≠ 0 := by simpa using hd 0
  refine ⟨af',ef',ag',eg'',?_,mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr nd)
    (power_ne _ _)) (power_ne _ _)⟩
  calc
    wronskian (flipArg f) (flipArg g) z = -wronskian f g (1-z) := by
      unfold wronskian
      rw [(flipDeriv (f := f) af).deriv,(flipDeriv (f := g) ag).deriv]
      unfold flipArg
      ring
    _ = _ := by
      change wronskian f g (1-z) = _ at ew
      simp only [ew,sub_sub_cancel,show -(1-d) = d-1 by ring,
        show 1-d-a-b-1 = -c by dsimp [d]; ring]
      ring

end JointExpansions.AN14
