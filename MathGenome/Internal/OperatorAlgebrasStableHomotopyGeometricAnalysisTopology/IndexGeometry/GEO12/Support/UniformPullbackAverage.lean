import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_06
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ExcisionKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.UniformPullbackAverage
noncomputable section
open JointExpansions.AN19 MeasureTheory Filter Topology TopologicalSpace Set
open JointExpansions.AN19.CompactSymbolTransform JointExpansions.AN19.AmplitudeReduction
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Equivariant.LocalAverage
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

variable {D H G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace H]
  {I : ModelWithCorners ℝ D H} [TopologicalSpace G] [ChartedSpace H G]
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace Smooth
variable {s : Set V} {p : G → V → W} [IsManifold I ∞ G]

lemma deriv (hp : Smooth I s p) : Smooth I s (fun g => fderiv ℝ (p g)) := by
  intro g x hx
  have h := ContMDiffAt.mfderiv (fun (z : G × V) t => p z.1 t) Prod.snd
    ((hp g x hx).comp ((g,x),x)
      ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd))
    (contMDiffAt_snd (n := ∞)) (by simp)
  rw [← inTangentCoordinates_model_space (I := 𝓘(ℝ,V)) (I' := 𝓘(ℝ,W))
    Prod.snd (fun z : G × V => p z.1 z.2) (fun z : G × V => fderiv ℝ (p z.1) z.2) (g,x)]
  simp only [mfderiv_eq_fderiv] at h
  exact h

lemma words {f : G → V → ℂ} (h : Smooth I s f) (l : List V) :
    Smooth I s (fun g => partials l (f g)) := by
  induction l with
  | nil => exact h
  | cons v l ih =>
    intro g x hx
    exact (ih.deriv g x hx).clm_apply contMDiffAt_const

lemma slice (hp : Smooth I s p) (g : G) : ContDiffOn ℝ ∞ (p g) s := by
  intro x hx
  exact (contMDiffAt_iff_contDiffAt.mp
    ((hp g x hx).comp x (f := fun y => (g,y)) (contMDiffAt_const.prodMk contMDiffAt_id))).contDiffWithinAt

variable [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [IsFiniteMeasure μ]

lemma integrable (hp : Smooth I s p) {x : V} (hx : x ∈ s) :
    Integrable (fun g => p g x) μ := by
  have c : Continuous (fun g => p g x) :=
    continuous_iff_continuousAt.mpr fun g => (hp g x hx).continuousAt.comp
      (f := fun k => (k,x)) (by fun_prop)
  exact c.integrable_of_hasCompactSupport (.of_compactSpace _)

variable [FiniteDimensional ℝ V]
lemma derivative_integral (hp : Smooth I s p) (hs : IsOpen s) {x : V} (hx : x ∈ s) :
    HasFDerivAt (fun y => ∫ g, p g y ∂μ) (∫ g, fderiv ℝ (p g) x ∂μ) x := by
  obtain ⟨K,hK,hn,sub⟩ := exists_compact_subset hs hx
  obtain ⟨C,hC⟩ := (isCompact_univ.prod hK).exists_bound_of_continuousOn
    (f := fun z : G × V => fderiv ℝ (p z.1) z.2)
    (fun z hz => (hp.deriv _ _ (sub hz.2)).continuousAt.continuousWithinAt)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y g => p g y) (F' := fun y g => fderiv ℝ (p g) y)
    (mem_interior_iff_mem_nhds.mp hn) ?_ (hp.integrable hx)
    (hp.deriv.integrable hx).aestronglyMeasurable
    (ae_of_all _ fun g y hy => hC (g,y) ⟨trivial,hy⟩) (integrable_const C) ?_
  · exact Filter.Eventually.mono (hs.mem_nhds hx) fun y hy => (hp.integrable hy).aestronglyMeasurable
  · exact ae_of_all _ fun g y hy =>
      (((hp.slice g).contDiffAt (hs.mem_nhds (sub hy))).differentiableAt (by simp)).hasFDerivAt

lemma integral (hp : Smooth I s p) (hs : IsOpen s) :
    ContDiffOn ℝ ∞ (fun x => ∫ g, p g x ∂μ) s := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing W with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (hp.derivative_integral (μ := μ) hs hx).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    exact ⟨fun x hx => (hp.derivative_integral (μ := μ) hs hx).differentiableAt.differentiableWithinAt,
      by simp,(ih hp.deriv).congr fun x hx => (hp.derivative_integral hs hx).fderiv⟩

lemma partials_integral {f : G → V → ℂ} (hp : Smooth I s f) (hs : IsOpen s) (l : List V)
    {x : V} (hx : x ∈ s) :
    partials l (fun y => ∫ g, f g y ∂μ) x = ∫ g, partials l (f g) x ∂μ := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    have e : partials l (fun y => ∫ g, f g y ∂μ) =ᶠ[𝓝 x]
        fun y => ∫ g, partials l (f g) y ∂μ := Filter.Eventually.mono (hs.mem_nhds hx) fun _ h => ih h
    change fderiv ℝ (partials l _) x v = ∫ g, fderiv ℝ (partials l (f g)) x v ∂μ
    rw [e.fderiv_eq, ((hp.words l).derivative_integral (μ := μ) hs hx).fderiv,
      ContinuousLinearMap.integral_apply ((hp.words l).deriv.integrable hx)]
end Smooth

section UniformEstimates
open Coordinate
variable {n : ℕ} {U : Opens (E n)} {F : G → E n → E n} {S : Set G}
  [IsManifold I ∞ G] {m : ℝ} {p : G → Amplitude n}
open KernelLimit (rho_pos)

def Regular (I : ModelWithCorners ℝ D H) (S : Set G) (s : Set V) (f : G → V → W) : Prop :=
  ∀ g ∈ S, ∀ x ∈ s, ContMDiffAt (I.prod 𝓘(ℝ,V)) 𝓘(ℝ,W) ∞
    (fun z : G × V => f z.1 z.2) (g,x)

namespace Regular
variable {s : Set V} {f : G → V → W}

lemma cont (h : Regular I S s f) : ContinuousOn (Function.uncurry f) (S ×ˢ s) :=
  fun _ hz => (h _ hz.1 _ hz.2).continuousAt.continuousWithinAt

lemma slice (h : Regular I S s f) {g : G} (hg : g ∈ S) : ContDiffOn ℝ ∞ (f g) s :=
  fun x hx => (contMDiffAt_iff_contDiffAt.mp
    ((h g hg x hx).comp x (f := fun y => (g,y)) (contMDiffAt_const.prodMk contMDiffAt_id))).contDiffWithinAt

lemma deriv (h : Regular I S s f) : Regular I S s (fun g => fderiv ℝ (f g)) := by
  intro g hg x hx
  have hd := ContMDiffAt.mfderiv (fun (z : G × V) t => f z.1 t) Prod.snd
    ((h g hg x hx).comp ((g,x),x)
      ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd))
    (contMDiffAt_snd (n := ∞)) (by simp)
  rw [← inTangentCoordinates_model_space (I := 𝓘(ℝ,V)) (I' := 𝓘(ℝ,W))
    Prod.snd (fun z : G × V => f z.1 z.2) (fun z : G × V => fderiv ℝ (f z.1) z.2) (g,x)]
  simp only [mfderiv_eq_fderiv] at hd
  exact hd

lemma dir (h : Regular I S s f) (v : V) :
    Regular I S s (fun g x => fderiv ℝ (f g) x v) :=
  fun g hg x hx => (h.deriv g hg x hx).clm_apply contMDiffAt_const
end Regular

structure Data (I : ModelWithCorners ℝ D H) (S : Set G) (U : Opens (E n)) (F : G → E n → E n) : Prop where
  compact : IsCompact S
  patches : ∀ g ∈ S, Patch U (F g)
  forward : Regular I S (U : Set _) F
  mean : Regular I S (kernelDomain U : Set _) (fun g => meanDF (F g))
  inv : Regular I S (kernelDomain U : Set _) (fun g z => dualInv (meanDF (F g) z))

/-- Chain-rule expressions on a compact parameter set. The pull constructor uses one fixed symbol, so that compact bounds can be taken on the image of the entire parameter set. -/
inductive UniformOrder (I : ModelWithCorners ℝ D H) (S : Set G) (U : Opens (E n))
    (F : G → E n → E n) : ℝ → (G → Amplitude n) → Prop
  | zero (m : ℝ) : UniformOrder I S U F m 0
  | smooth {c : G → Base n → ℂ} (hc : Regular I S (kernelDomain U : Set _) c) :
      UniformOrder I S U F 0 (fun g w => c g (base w))
  | linear {L : G → Base n → E n →L[ℝ] ℂ} (hl : Regular I S (kernelDomain U : Set _) L) :
      UniformOrder I S U F 1 (fun g w => L g (base w) w.2.2)
  | pull {Y : Set (E n)} {a : Sym n} {m : ℝ} (hf : ∀ g ∈ S, MapsTo (F g) U Y)
      (ha : IsSymbol Y m a) : UniformOrder I S U F m (fun g => a ∘ coord (F g))
  | add {m : ℝ} {a b : G → Amplitude n} : UniformOrder I S U F m a →
      UniformOrder I S U F m b → UniformOrder I S U F m (a+b)
  | mul {m k : ℝ} {a b : G → Amplitude n} : UniformOrder I S U F m a →
      UniformOrder I S U F k b → UniformOrder I S U F (m+k) (a*b)
  | congr {m : ℝ} {a b : G → Amplitude n} : UniformOrder I S U F m a →
      (∀ g ∈ S, EqOn (a g) (b g) (domain U)) → UniformOrder I S U F m b

namespace UniformOrder
lemma slice (hp : UniformOrder I S U F m p) {g : G} (hg : g ∈ S) :
    Coordinate.Order U (F g) m (p g) := by
  induction hp with
  | zero => exact .zero _
  | smooth hc => exact .smooth (hc.slice hg)
  | linear hl => exact .linear (hl.slice hg)
  | pull hf ha => exact .pull (hf g hg) ha
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb
  | congr _ he ha => exact ha.congr (he g hg)

lemma sum {ι : Type} (s : Finset ι) {q : ι → G → Amplitude n}
    (hq : ∀ i, UniformOrder I S U F m (q i)) : UniformOrder I S U F m (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact .add (hq i) ih

lemma first (h : Data I S U F) {v : Arg n} {d : ℝ} (hv : Direction v d) (i : Fin n) :
    UniformOrder I S U F (0-d) (fun g w => ((fderiv ℝ (coord (F g)) w v).1 i : ℂ)) := by
  rcases hv with ⟨rfl,_⟩|⟨rfl,he⟩
  · rw [sub_zero]
    have hx : Regular I S (kernelDomain U : Set _) (fun g (z : Base n) => evalC i (fderiv ℝ (F g) z.1 v.1)) := by
      intro g hg z hz
      exact (evalC i).contDiff.contMDiff.contMDiffAt.comp (g,z)
        (f := fun p : G × Base n => fderiv ℝ (F p.1) p.2.1 v.1)
        ((h.forward.dir v.1 g hg z.1 hz.1).comp (g,z)
          (f := fun p => (p.1,p.2.1))
          (contMDiffAt_fst.prodMk (contDiff_fst.contMDiff.contMDiffAt.comp _ contMDiffAt_snd)))
    apply (UniformOrder.smooth hx).congr
    intro g hg w hw
    dsimp only
    rw [coord_deriv (h.patches g hg) hw]
    rfl
  · apply (UniformOrder.zero _).congr
    intro g hg w hw
    have hf : v.1 = 0 := congrArg Prod.fst he
    simp [coord_deriv (h.patches g hg) hw,hf]

lemma second (h : Data I S U F) {v : Arg n} {d : ℝ} (hv : Direction v d) (i : Fin n) :
    UniformOrder I S U F (1-d) (fun g w => ((fderiv ℝ (coord (F g)) w v).2 i : ℂ)) := by
  let B := fun g z => dualInv (meanDF (F g) z)
  rcases hv with ⟨rfl,he⟩|⟨rfl,he⟩
  · rw [sub_zero]
    have hl : Regular I S (kernelDomain U : Set _)
        (fun g z => (evalC i).comp (fderiv ℝ (B g) z (base v))) := by
      intro g hg z hz
      exact contMDiffAt_const.clm_comp (h.inv.dir (base v) g hg z hz)
    apply (UniformOrder.linear hl).congr
    intro g hg w hw
    dsimp only
    rw [coord_deriv (h.patches g hg) hw,he,map_zero,zero_add]
    rfl
  · rw [sub_self]
    have hc : Regular I S (kernelDomain U : Set _) (fun g z => evalC i (B g z v.2.2)) := by
      intro g hg z hz
      exact (evalC i).contDiff.contMDiff.contMDiffAt.comp (g,z)
        (f := fun p : G × Base n => B p.1 p.2 v.2.2)
        ((h.inv g hg z hz).clm_apply contMDiffAt_const)
    apply (UniformOrder.smooth hc).congr
    intro g hg w hw
    dsimp only
    rw [coord_deriv (h.patches g hg) hw,he,map_zero,zero_apply,add_zero]
    rfl

lemma pull_derivative {Y : Set (E n)} {a : Sym n} (hf : ∀ g ∈ S, MapsTo (F g) U Y)
    (ha : IsSymbol Y m a) (h : Data I S U F) {v : Arg n} {d : ℝ} (hv : Direction v d) :
    UniformOrder I S U F (m-d) (fun g => Dv v (a ∘ coord (F g))) := by
  have hx (i : Fin n) := (first h hv i).mul (UniformOrder.pull hf (deriv_symbols ha i).1)
  have hy (i : Fin n) := (second h hv i).mul (UniformOrder.pull hf (deriv_symbols ha i).2)
  have ax := UniformOrder.sum Finset.univ hx
  have ay := UniformOrder.sum Finset.univ hy
  rw [show 0-d+m = m-d by ring] at ax
  rw [show 1-d+(m-1) = m-d by ring] at ay
  apply (ax.add ay).congr
  intro g hg w hw
  have hm : coord (F g) w ∈ Y ×ˢ Set.univ := ⟨hf g hg hw.1,trivial⟩
  have hd := (ha.2.1.contDiffAt ((ha.1.prod isOpen_univ).mem_nhds hm)).differentiableAt (by simp)
  have hc := ((coord_smooth (h.patches g hg)).contDiffAt ((domain_open U).mem_nhds hw)).differentiableAt (by simp)
  dsimp only [Dv]
  rw [fderiv_comp w hd hc,ContinuousLinearMap.comp_apply,decompose]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply,Function.comp_apply]

lemma derivative (hp : UniformOrder I S U F m p) (h : Data I S U F)
    {v : Arg n} {d : ℝ} (hv : Direction v d) :
    UniformOrder I S U F (m-d) (fun g => Dv v (p g)) := by
  have diff {k : ℝ} {a : G → Amplitude n} (ha : UniformOrder I S U F k a)
      {g : G} (hg : g ∈ S) {w : Arg n} (hw : w ∈ domain U) :=
    (((ha.slice hg).regular (h.patches g hg)).contDiffAt
      ((domain_open U).mem_nhds hw)).differentiableAt (by simp)
  induction hp with
  | zero => apply (UniformOrder.zero _).congr; intro g hg w hw; simp [Dv]
  | @smooth c hc =>
    have he (g : G) (hg : g ∈ S) (w : Arg n) (hw : w ∈ domain U) :
        Dv v (fun y => c g (base y)) w = fderiv ℝ (c g) (base w) (base v) := by
      have hd := ((hc.slice hg).contDiffAt ((kernelDomain U).isOpen.mem_nhds
        (show base w ∈ kernelDomain U from ⟨hw.1,hw.2.1⟩))).differentiableAt (by simp)
      exact DFunLike.congr_fun (hd.hasFDerivAt.comp w (baseL n).hasFDerivAt).fderiv v
    rcases hv with ⟨rfl,_⟩|⟨rfl,hv⟩
    · rw [sub_zero]
      exact (UniformOrder.smooth (hc.dir (base v))).congr fun g hg w hw => (he g hg w hw).symm
    · apply (UniformOrder.zero _).congr
      intro g hg w hw
      dsimp only
      rw [he g hg w hw,hv,map_zero]; rfl
  | @linear L hl =>
    rcases hv with ⟨rfl,hv⟩|⟨rfl,hv⟩
    · rw [sub_zero]
      apply (UniformOrder.linear (hl.dir (base v))).congr
      intro g hg w hw
      dsimp only [Dv]
      rw [linear_deriv (hl.slice hg) hw,hv,map_zero,zero_add]
    · rw [sub_self]
      have hs : Regular I S (kernelDomain U : Set _) (fun g z => L g z v.2.2) :=
        fun g hg z hz => (hl g hg z hz).clm_apply contMDiffAt_const
      apply (UniformOrder.smooth hs).congr
      intro g hg w hw
      dsimp only [Dv]
      rw [linear_deriv (hl.slice hg) hw,hv,map_zero,zero_apply,add_zero]
  | pull hf ha => exact pull_derivative hf ha h hv
  | add ha hb ia ib =>
    apply (ia.add ib).congr
    intro g hg w hw
    dsimp only [Dv,Pi.add_apply]
    rw [fderiv_add (diff ha hg hw) (diff hb hg hw)]
    rfl
  | @mul m k a b ha hb ia ib =>
    have ax := ia.mul hb
    have ay := ha.mul ib
    rw [show m-d+k=m+k-d by ring] at ax
    rw [show m+(k-d)=m+k-d by ring] at ay
    apply (ax.add ay).congr
    intro g hg w hw
    dsimp only [Dv,Pi.mul_apply]
    rw [fderiv_mul (diff ha hg hw) (diff hb hg hw)]
    simp [Dv,mul_comm,add_comm]
  | congr _ he ih =>
    apply ih.congr
    intro g hg w hw
    exact DFunLike.congr_fun (((he g hg).eventuallyEq_of_mem
      ((domain_open U).mem_nhds hw)).fderiv (𝕜 := ℝ)).eq_of_nhds v

lemma word (hp : UniformOrder I S U F m p) (h : Data I S U F) (l : List (Arg n)) {d : ℝ}
    (hv : ∀ v ∈ l, Direction v d) :
    UniformOrder I S U F (m - l.length * d) (fun g => partials l (p g)) := by
  induction l with
  | nil => simpa [partials] using hp
  | cons v l ih =>
    have hd := (ih (fun w hw => hv w (by simp [hw]))).derivative h (hv v (by simp))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,
      show m - ((l.length : ℝ) + 1)*d = m-l.length*d-d by ring]
    exact hd

lemma comparison (h : Data I S U F) {K : Set (Base n)}
    (hs : K ⊆ (kernelDomain U : Set _)) (hk : IsCompact K) (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ S, ∀ z ∈ K, ∀ ζ,
      rho (dualInv (meanDF (F g) z) ζ) ^ m ≤ C * rho ζ ^ m := by
  have sub := prod_mono (Subset.refl S) hs
  obtain ⟨A,hA⟩ := (h.compact.prod hk).exists_bound_of_continuousOn (h.inv.cont.mono sub)
  obtain ⟨B,hB⟩ := (h.compact.prod hk).exists_bound_of_continuousOn
    ((transposeR n).continuous.comp_continuousOn (h.mean.cont.mono sub))
  let C := max 1 (max A B)
  have hc : 1 ≤ C := le_max_left _ _
  have hp : 0 < C := zero_lt_one.trans_le hc
  refine ⟨C ^ |m|,by positivity,fun g hg z hz ζ => ?_⟩
  let η := dualInv (meanDF (F g) z) ζ
  rcases le_total 0 m with hm | hm
  · rw [abs_of_nonneg hm, ← Real.mul_rpow hp.le (rho_pos ζ).le]
    exact Real.rpow_le_rpow (rho_pos η).le (rho_linear hc
      ((hA (g,z) ⟨hg,hz⟩).trans ((le_max_left A B).trans (le_max_right _ _))) ζ) hm
  · have hb := rho_linear (A := transposeR n (meanDF (F g) z)) hc ((hB (g,z) ⟨hg,hz⟩).trans
      ((le_max_right A B).trans (le_max_right _ _))) η
    rw [show transposeR n (meanDF (F g) z) η = ζ from transpose_dualInv
      ((h.patches g hg).2.2 z (hs hz)) ζ] at hb
    have he := Real.rpow_le_rpow (rho_pos ζ).le hb (neg_nonneg.mpr hm)
    rw [Real.mul_rpow hp.le (rho_pos η).le, Real.rpow_neg (rho_pos η).le,
      Real.rpow_neg (rho_pos ζ).le] at he
    rw [abs_of_nonpos hm]
    have hη := Real.rpow_pos_of_pos (rho_pos η) m
    have hζ := Real.rpow_pos_of_pos (rho_pos ζ) m
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hζ hη, one_mul] at he
    exact he

lemma bound (hp : UniformOrder I S U F m p) (h : Data I S U F) {K : Set (Base n)}
    (hs : K ⊆ (kernelDomain U : Set _)) (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ S, ∀ z ∈ K, ∀ ζ, ‖p g (z.1,z.2,ζ)‖ ≤ C * rho ζ ^ m := by
  have sub := prod_mono (Subset.refl S) hs
  induction hp with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | smooth hc =>
    obtain ⟨C,hC⟩ := (h.compact.prod hk).exists_bound_of_continuousOn (hc.cont.mono sub)
    exact ⟨|C|,abs_nonneg _,fun g hg z hz ζ => by
      simpa [base] using (hC (g,z) ⟨hg,hz⟩).trans (le_abs_self _)⟩
  | linear hl =>
    obtain ⟨C,hC⟩ := (h.compact.prod hk).exists_bound_of_continuousOn (hl.cont.mono sub)
    refine ⟨|C|,abs_nonneg _,fun g hg z hz ζ => ?_⟩
    rw [Real.rpow_one]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hC (g,z) ⟨hg,hz⟩).trans (le_abs_self _))
      (Real.le_sqrt_of_sq_le (by simp)) (norm_nonneg _) (abs_nonneg _))
  | @pull Y a m hf ha =>
    let f := fun z : G × Base n => F z.1 z.2.1
    have cf : ContinuousOn f (S ×ˢ K) := h.forward.cont.comp
      (s := S ×ˢ K) (f := fun z : G × Base n => (z.1,z.2.1)) (by fun_prop) (fun _ hz => ⟨hz.1,(hs hz.2).1⟩)
    have hy : f '' (S ×ˢ K) ⊆ Y := image_subset_iff.mpr fun z hz => hf _ hz.1 (hs hz.2).1
    obtain ⟨A,hA,ha'⟩ := ha.2.2 _ hy ((h.compact.prod hk).image_of_continuousOn cf) 0 0
    have he : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
    simp only [mixed,he,List.map_nil,List.nil_append,partials,List.foldr_nil,Pi.zero_apply,
      Finset.sum_const_zero,Nat.cast_zero,sub_zero] at ha'
    obtain ⟨B,hB,hb⟩ := comparison h hs hk m
    refine ⟨A * B,mul_nonneg hA hB,fun g hg z hz ζ => ?_⟩
    rw [mul_assoc]
    exact (ha' _ ⟨(g,z),⟨hg,hz⟩,rfl⟩ _).trans (mul_le_mul_of_nonneg_left (hb g hg z hz ζ) hA)
  | add _ _ ha hb =>
    obtain ⟨A,hA,ha⟩ := ha
    obtain ⟨B,hB,hb⟩ := hb
    refine ⟨A+B,add_nonneg hA hB,fun g hg z hz ζ => ?_⟩
    simp only [Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha g hg z hz ζ) (hb g hg z hz ζ))
  | mul _ _ ha hb =>
    obtain ⟨A,hA,ha⟩ := ha
    obtain ⟨B,hB,hb⟩ := hb
    refine ⟨A*B,mul_nonneg hA hB,fun g hg z hz ζ => ?_⟩
    rw [Pi.mul_apply,Pi.mul_apply,norm_mul,Real.rpow_add (rho_pos ζ),mul_mul_mul_comm]
    exact mul_le_mul (ha g hg z hz ζ) (hb g hg z hz ζ) (norm_nonneg _) ((norm_nonneg _).trans (ha g hg z hz ζ))
  | congr _ he ha =>
    obtain ⟨C,hC,ha⟩ := ha
    refine ⟨C,hC,fun g hg z hz ζ => ?_⟩
    rw [← he g hg (show (z.1,z.2,ζ) ∈ domain U from ⟨(hs hz).1,(hs hz).2,trivial⟩)]
    exact ha g hg z hz ζ

lemma family (hp : UniformOrder I S U F m p) (h : Data I S U F)
    (hr : Smooth I (domain U) p) (hz : ∀ g ∉ S, p g = 0) : Family I U m p := by
  refine ⟨hr,?_⟩
  intro K hs hk L ht hl α γ β
  let x := (coords α).map (fun v => (v,(0 : E n),(0 : E n)))
  let y := (coords γ).map (fun v => ((0 : E n),v,(0 : E n)))
  let ξ := (coords β).map (fun v => ((0 : E n),(0 : E n),v))
  have hd := hp.word h ξ (d := 1) (by
    intro v hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    exact .inr ⟨rfl,rfl⟩)
  have hh := hd.word h (x ++ y) (d := 0) (by
    intro v hv
    apply Or.inl
    refine ⟨rfl,?_⟩
    rcases List.mem_append.mp hv with hv|hv <;>
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv <;> rfl)
  have he : ξ.length = ∑ i, β i := by
    simp [ξ,coords,List.length_flatMap,← List.sum_toFinset _ (List.nodup_finRange n)]
  simp only [mul_zero,sub_zero,mul_one,he] at hh
  obtain ⟨C,hC,ha⟩ := hh.bound h (Set.prod_mono hs ht) (hk.prod hl)
  refine ⟨C,hC,fun g t ht s hs ζ => ?_⟩
  by_cases hg : g ∈ S
  · simpa only [partials,List.foldr_append,x,y,ξ,Bookkeeping.degree] using ha g hg (t,s) ⟨ht,hs⟩ ζ
  rw [hz g hg]
  have zero (l : List (Arg n)) : partials l (0 : Amplitude n) = 0 := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      funext w
      change fderiv ℝ (partials l (0 : Amplitude n)) w v = 0
      rw [ih]
      simp
  rw [zero,Pi.zero_apply,norm_zero]
  exact mul_nonneg hC (Real.rpow_nonneg (rho_pos _).le _)
end UniformOrder

section Parameter
variable [Group G] [LieGroup I ∞ G] [CompactSpace G]

/-- Translate a chart so the chosen point maps into the interior of its extended target. This permits ordinary differentiation of the segment integral. -/
lemma parameterChart (I : ModelWithCorners ℝ D H) [LieGroup I ∞ G] (g : G) :
    ∃ (u : G → D) (v : D → G), ContMDiffAt I 𝓘(ℝ,D) ∞ u g ∧
      (∀ᶠ z in 𝓝 (u g), ContMDiffAt 𝓘(ℝ,D) I ∞ v z) ∧ ∀ᶠ t in 𝓝 g, v (u t) = t := by
  let e := extChartAt I g
  obtain ⟨y,hy⟩ := interior_extChartAt_target_nonempty I g
  let a := e.symm y * g⁻¹
  have ea : a * g = e.symm y := by simp [a]
  have hm : a * g ∈ (chartAt H g).source := by
    rw [ea,← extChartAt_source I]
    exact e.map_target (interior_subset hy)
  have ht : ContMDiffAt I I ∞ (fun t => a * t) g := contMDiffAt_const.mul contMDiffAt_id
  refine ⟨fun t => e (a * t),fun z => a⁻¹ * e.symm z,
    (contMDiffAt_extChartAt' hm).comp g ht,?_,?_⟩
  · dsimp only
    rw [ea,e.right_inv (interior_subset hy)]
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    exact contMDiffAt_const.mul ((contMDiffOn_extChartAt_symm g).contMDiffAt (mem_interior_iff_mem_nhds.mp hz))
  filter_upwards [ht.continuousAt.eventually ((chartAt H g).open_source.mem_nhds hm)] with t h
  have he : a * t ∈ e.source := by rw [show e.source = _ from extChartAt_source I g]; exact h
  rw [e.left_inv he,inv_mul_cancel_left]


lemma mean_regular [IsTopologicalGroup G] {P : Set G} (ho : IsOpen P)
    (hf : Regular I P (U : Set _) F) (hp : ∀ g ∈ P, Patch U (F g)) :
    Regular I P (kernelDomain U : Set _) (fun g => meanDF (F g)) := by
  letI : FiniteDimensional ℝ D := FiniteDimensional.of_locallyCompact_manifold G I
  intro g hg z hz
  obtain ⟨u,v,hu,hv,he⟩ := parameterChart I g
  have hvg : v (u g) ∈ P := he.self_of_nhds.symm ▸ hg
  obtain ⟨B,hs,hB,huB⟩ := mem_nhds_iff.mp (inter_mem hv
    (hv.self_of_nhds.continuousAt.preimage_mem_nhds (ho.mem_nhds hvg)))
  let l := fun w : (D × Base n) × ℝ => w.1.2.2 + w.2 • (w.1.2.1 - w.1.2.2)
  let Ω := (fun w : (D × Base n) × ℝ => w.1.1) ⁻¹' B ∩ l ⁻¹' (U : Set _)
  have hl : ContDiff ℝ ∞ l := by unfold l; fun_prop
  have hΩ : IsOpen Ω := (hB.preimage (by fun_prop)).inter (U.isOpen.preimage hl.continuous)
  have sub : (B ×ˢ (kernelDomain U : Set _)) ×ˢ Icc (0:ℝ) 1 ⊆ Ω := by
    intro w hw
    exact ⟨hw.1.1,segment_mem (hp g hg).1 (z := w.1.2) hw.1.2
      (by rw [uIcc_of_le zero_le_one]; exact hw.2)⟩
  have hd : ContDiffOn ℝ ∞
      (fun w : (D × Base n) × ℝ => fderiv ℝ (F (v w.1.1)) (l w)) Ω := by
    intro w hw
    apply ContDiffAt.contDiffWithinAt
    apply contMDiffAt_iff_contDiffAt.mp
    exact (hf.deriv _ (hs hw.1).2 _ hw.2).comp w
      (f := fun p => (v p.1.1,l p))
      (((show ContMDiffAt 𝓘(ℝ,D) I ∞ v w.1.1 from (hs hw.1).1).comp w (f := fun p => p.1.1)
        (show ContDiff ℝ ∞ (fun p : (D × Base n) × ℝ => p.1.1) by fun_prop).contMDiff.contMDiffAt).prodMk
          hl.contMDiff.contMDiffAt)
  have hav := average_smooth (hB.prod (kernelDomain U).isOpen) hΩ sub hd
  have hm : ContDiffAt ℝ ∞ (fun p : D × Base n => meanDF (F (v p.1)) p.2) (u g,z) := by
    unfold meanDF
    simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact hav.contDiffAt ((hB.prod (kernelDomain U).isOpen).mem_nhds ⟨huB,hz⟩)
  apply (hm.contMDiffAt.comp (g,z) (f := fun w => (u w.1,w.2))
    ((hu.comp _ contMDiffAt_fst).prodMk_space contMDiffAt_snd)).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually he] with w hw
  simp [hw]
end Parameter
end UniformEstimates
variable {n : ℕ} {U : Opens (E n)} {m : ℝ} {p : G → Amplitude n}
  [IsManifold I ∞ G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [IsFiniteMeasure μ]

lemma Family.slice (h : Family I U m p) (g : G) : IsAmplitude U m (p g) := by
  refine ⟨U.isOpen,h.smooth.slice g,?_⟩
  intro K hK cK L hL cL α γ β
  obtain ⟨C,hc,bd⟩ := h.bound K hK cK L hL cL α γ β
  exact ⟨C,hc,bd g⟩

lemma Family.integrate (h : Family I U m p) (μ : Measure G) [IsFiniteMeasure μ] :
    IsAmplitude U m (mean μ p) := by
  have ho := U.isOpen.prod (U.isOpen.prod (isOpen_univ (X := E n)))
  refine ⟨U.isOpen,h.smooth.integral ho,?_⟩
  intro K hK cK L hL cL α γ β
  obtain ⟨C,hc,bd⟩ := h.bound K hK cK L hL cL α γ β
  refine ⟨C * μ.real univ,mul_nonneg hc measureReal_nonneg,?_⟩
  intro x hx y hy ξ
  unfold mean
  rw [h.smooth.partials_integral ho _ ⟨hK hx,hL hy,trivial⟩,mul_right_comm C]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun g => bd g x hx y hy ξ)

variable {χ : E n → ℂ} {b : ℕ → G → Amplitude n}
lemma Expansion.integrate (h : Expansion I U m p χ b) (μ : Measure G) [IsFiniteMeasure μ] :
    ClassicalAmplitude U m (mean μ p) := by
  refine ⟨h.toFamily.integrate μ,χ,fun j => mean μ (b j),h.cutoff,?_,?_⟩
  · intro j
    refine ⟨(h.regular j).integral (U.isOpen.prod (U.isOpen.prod (isOpen_ne_fun continuous_id continuous_const)
      )),?_⟩
    intro x hx y hy ξ hξ r hr
    unfold mean
    simp_rw [h.homogeneous j _ x hx y hy ξ hξ r hr,integral_smul]
  intro N hN
  have he : (fun w : E n × E n × E n => mean μ p w -
      ∑ j ∈ Finset.range N, χ w.2.2 * mean μ (b j) w) =ᶠ[𝓝ˢ ((U : Set _) ×ˢ (U : Set _) ×ˢ univ)]
      mean μ (residual p χ b N) := by
    filter_upwards [(U.isOpen.prod (U.isOpen.prod isOpen_univ)).mem_nhdsSet_self] with w hw
    have hi (j : ℕ) (_ : j ∈ Finset.range N) : Integrable (fun g => χ w.2.2 * b j g w) μ := by
      by_cases hz : w.2.2 = 0
      · simp [hz,h.cutoff.2.1.self_of_nhds]
      exact ((h.regular j).integrable ⟨hw.1,hw.2.1,hz⟩).const_mul _
    unfold mean residual
    rw [integral_sub (h.smooth.integrable hw) (integrable_finsetSum _ hi),
      integral_finsetSum _ hi]
    simp_rw [integral_const_mul]
  obtain ⟨ho,hs,hb⟩ := (h.rest N hN).integrate μ
  refine ⟨ho,hs.congr (fun w hw => (he.filter_mono (nhds_le_nhdsSet hw)).self_of_nhds),?_⟩
  intro K hK cK L hL cL α γ β
  obtain ⟨C,hc,hC⟩ := hb K hK cK L hL cL α γ β
  refine ⟨C,hc,fun x hx y hy ξ => ?_⟩
  rw [AmplitudeReduction.partials_congr (he.filter_mono (nhds_le_nhdsSet ⟨hK hx,hL hy,trivial⟩))]
  exact hC x hx y hy ξ

open KernelLimit

lemma Family.uniformY (h : Family I U m p) (α : MI n) (S : Set (E n × E n))
    (hs : S ⊆ (kernelDomain U : Set _)) (hc : IsCompact S) :
    ∃ C : ℝ, ∀ g z, z ∈ S → ∀ ξ,
    ‖yWord (blocks (List.finRange n) α) (p g) (z.1,z.2,ξ)‖ ≤ C * rho ξ ^ m := by
  obtain ⟨C,_,bd⟩ := h.bound (Prod.fst '' S) (image_subset_iff.mpr (fun _ hz => (hs hz).1))
    (hc.image continuous_fst) (Prod.snd '' S) (image_subset_iff.mpr (fun _ hz => (hs hz).2))
    (hc.image continuous_snd) 0 α 0
  refine ⟨C,fun g z hz ξ => ?_⟩
  have hh := bd g z.1 (mem_image_of_mem _ hz) z.2 (mem_image_of_mem _ hz) ξ
  have emp : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
  simp only [emp,List.map_nil,List.nil_append,List.append_nil,Bookkeeping.degree,Pi.zero_apply,
    Finset.sum_const_zero,Nat.cast_zero,sub_zero] at hh
  let v := fun i : Fin n => ((0 : E n),EuclideanSpace.single i (1:ℝ),(0 : E n))
  have e : (coords α).map (fun x => ((0 : E n),x,(0 : E n))) =
      (blocks (List.finRange n) α).map v := by
    simp [blocks,coords,List.map_flatMap,v]
  rw [e] at hh
  simp only [partials,List.foldr_map] at hh
  exact hh


/-- Moving each frequency factor to the input variable either differentiates
the amplitude or changes the test. All constants below are independent of g. -/
lemma testedWord (hp : ∀ g, smoothAmp U (p g)) (l : List (Fin n))
    (bd : ∀ t : List (Fin n), t.Sublist l → ∀ φ : KernelTest U, ∃ C : ℝ, ∀ g z,
      z ∈ tsupport φ → ∀ ξ, ‖yWord t (p g) (z.1,z.2,ξ)‖ ≤ C * rho ξ ^ m)
    (φ : KernelTest U) :
    ∃ C : ℝ, ∀ g ξ, ‖(l.map factor).prod ξ * ∫ z, tested (p g) φ ξ z‖ ≤ C * rho ξ ^ m := by
  induction l using List.reverseRecOn generalizing p φ with
  | nil =>
    obtain ⟨A,hA⟩ := bd [] (by simp) φ
    have hi := (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
      (μ := volume)).norm
    refine ⟨A * ∫ z, ‖φ z‖,fun g ξ => ?_⟩
    simp only [List.map_nil,List.prod_nil,Pi.one_apply,one_mul]
    rw [mul_right_comm A,← integral_const_mul]
    apply norm_integral_le_of_norm_le (hi.const_mul _)
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ tsupport φ
    · simp only [tested,norm_mul,wave,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,one_mul]
      exact mul_le_mul_of_nonneg_right (hA g z hz ξ) (norm_nonneg _)
    · simp [tested,image_eq_zero_of_notMem_tsupport hz]
  | append_singleton l i ih =>
    have low := fun t ht => bd t (List.Sublist.trans ht (List.sublist_append_left l [i]))
    obtain ⟨a,ha⟩ := ih hp low φ
    obtain ⟨b,hb⟩ := ih hp low (dyTest U i φ)
    obtain ⟨c,hc⟩ := ih (p := fun g => dy i (p g)) (fun g => smooth_dy (hp g) i)
      (fun t ht ψ => by simpa [yWord,List.foldr_append] using bd (t ++ [i]) (ht.append_right [i]) ψ) φ
    refine ⟨a + (c + b),fun g ξ => ?_⟩
    simp only [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,Pi.mul_apply]
    rw [mul_assoc, factor, add_mul, one_mul, ← tested_ibp (hp g),mul_add,mul_add,add_mul,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha g ξ)
      ((norm_add_le _ _).trans (add_le_add (hc g ξ) (hb g ξ))))

lemma Family.majorant (h : Family I U m p) (φ : KernelTest U) :
    ∃ B : E n → ℝ, Integrable B ∧ ∀ g ξ, ‖∫ z, tested (p g) φ ξ z‖ ≤ B ξ := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((Module.finrank ℝ (E n) : ℝ) + m)
  have sub (t : List (Fin n)) (ht : t.Sublist (blocks (List.finRange n) (fun _ => k)))
      (ψ : KernelTest U) : ∃ C : ℝ, ∀ g z, z ∈ tsupport ψ → ∀ ξ,
        ‖yWord t (p g) (z.1,z.2,ξ)‖ ≤ C * rho ξ ^ m := by
    obtain ⟨α,rfl⟩ := sub_blocks _ (List.nodup_finRange n) _ _ ht
    exact h.uniformY α _ ψ.tsupport_subset ψ.hasCompactSupport
  obtain ⟨C,hC⟩ := testedWord (fun g => (h.slice g).2.1) _ sub φ
  refine ⟨_,(rho_int (n := n) (s := m - k) (by linarith)).const_mul C,fun g ξ => ?_⟩
  have bound := hC g ξ
  rw [blocks_prod,norm_mul,norm_pow] at bound
  have pos := rho_pos ξ
  rw [Real.rpow_sub pos,Real.rpow_natCast,← mul_div_assoc,le_div_iff₀ (pow_pos pos k),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le (prod_bound ξ) k)
    (norm_nonneg _)).trans bound

lemma Family.testedContinuous (h : Family I U m p) (φ : KernelTest U) :
    Continuous (fun w : (G × E n) × (E n × E n) => tested (p w.1.1) φ w.1.2 w.2) := by
  unfold tested
  refine (wave_cont.comp (f := fun w : (G × E n) × (E n × E n) =>
    (w.2.1 - w.2.2,w.1.2)) (by fun_prop)).mul ?_
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hz : w.2 ∈ tsupport φ
  · have hu := φ.tsupport_subset hz
    exact ((h.smooth w.1.1 (w.2.1,w.2.2,w.1.2) ⟨hu.1,hu.2,trivial⟩).continuousAt.comp
      (f := fun r : (G × E n) × (E n × E n) => (r.1.1,r.2.1,r.2.2,r.1.2)) (by fun_prop)).mul
        (φ.contDiff.continuous.comp continuous_snd).continuousAt
  · apply (continuousAt_const (x := w) (y := (0:ℂ))).congr
    filter_upwards [continuousAt_snd.eventually ((isClosed_tsupport φ).isOpen_compl.mem_nhds hz)]
      with z hzero
    simp [image_eq_zero_of_notMem_tsupport hzero]


lemma Family.testedIntegrable (h : Family I U m p) (φ : KernelTest U) (μ : Measure G)
    [IsFiniteMeasure μ] : Integrable (fun w : G × E n => ∫ z, tested (p w.1) φ w.2 z)
      (μ.prod volume) := by
  obtain ⟨B,hB,bd⟩ := h.majorant φ
  exact (hB.comp_snd μ).mono'
    ((h.testedContinuous φ).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    (ae_of_all _ fun w => bd w.1 w.2)


lemma Family.testedMean (h : Family I U m p) (φ : KernelTest U) (μ : Measure G)
    [IsFiniteMeasure μ] (ξ : E n) :
    (∫ g, ∫ z, tested (p g) φ ξ z ∂volume ∂μ) = ∫ z, tested (mean μ p) φ ξ z := by
  have hi : Integrable (Function.uncurry (fun g z => tested (p g) φ ξ z))
      (μ.prod volume) := by
    have c : Continuous (Function.uncurry (fun g z => tested (p g) φ ξ z)) :=
      (h.testedContinuous φ).comp (f := fun w : G × (E n × E n) => ((w.1,ξ),w.2)) ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
    apply c.integrable_of_hasCompactSupport
    apply (isCompact_univ.prod φ.hasCompactSupport).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_univ.prod (isClosed_tsupport φ))
    intro z hz
    exact ⟨trivial,subset_tsupport φ (right_ne_zero_of_mul (right_ne_zero_of_mul hz))⟩
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [tested,mean,integral_const_mul,integral_mul_const]

lemma Family.pairing (h : Family I U m p) (μ : Measure G) [IsFiniteMeasure μ]
    {K : G → Kernel U} (hk : ∀ g, IsAmplitudeKernel (p g) (K g))
    {R : Kernel U} (hr : IsAmplitudeKernel (mean μ p) R) (φ : KernelTest U) :
    Integrable (fun g => K g φ) μ ∧ R φ = ∫ g, K g φ ∂μ := by
  obtain ⟨θ,hθ⟩ := exists_cutoff n
  have hi := h.testedIntegrable φ μ
  obtain ⟨B,hB,bd⟩ := h.majorant φ
  have c := (h.testedContinuous φ).stronglyMeasurable.integral_prod_right' (ν := volume)
  have e (g : G) : K g φ = coeff n * ∫ ξ, ∫ z, tested (p g) φ ξ z := by
    apply tendsto_nhds_unique (hk g θ hθ φ)
    apply convergence_of_tested (h.slice g) φ hθ
    exact hB.mono' (c.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (bd g))
  have me : Integrable (fun ξ => ∫ z, tested (mean μ p) φ ξ z) := by
    simp_rw [← h.testedMean φ μ]
    exact hi.integral_prod_right
  have er := tendsto_nhds_unique (hr θ hθ φ) (convergence_of_tested (h.integrate μ) φ hθ me)
  simp_rw [e]
  refine ⟨hi.integral_prod_left.const_mul _,?_⟩
  rw [er, integral_const_mul, integral_integral_swap
    (f := fun g ξ => ∫ z, tested (p g) φ ξ z) hi]
  simp_rw [h.testedMean φ μ]

open Change

/-- A comparison with the diagonal at high frequency suffices to
identify the homogeneous term of any left symbol obtained by reduction. -/
lemma identify {W : Opens (E n)} {d a u : Sym n}
    (hd : HomogeneousOn W m d)
    (bound : ∀ x ∈ W, ∃ C R : ℝ, ∀ ξ, R < ‖ξ‖ →
      ‖u (x,ξ) - d (x,ξ)‖ ≤ C * rho ξ ^ (m-1))
    (ha : a ∈ LeadingSymbol W m u) (hc : ClassicalSymbol W m a) :
    PrincipalHomogeneous W m a d := by
  obtain ⟨θ,r,hr⟩ := hc
  refine ⟨θ,r,hr,?_⟩
  have eq : HomogeneousOn W m (d - r 0) := by
    intro x hx ξ hn t ht
    have h0 := (hr.2.2.1 0).1 x hx ξ hn t ht
    simp only [Nat.cast_zero,sub_zero] at h0
    rw [Pi.sub_apply,hd x hx ξ hn t ht,h0,Pi.sub_apply,smul_sub]
  suffices gap : ∀ x ∈ W, ∃ C R : ℝ, ∀ ξ, R < ‖ξ‖ →
      ‖(d - r 0) (x,ξ)‖ ≤ C * rho ξ ^ (m-1) by
    exact fun x hx ξ hn => sub_eq_zero.mp (C01_01.homogeneous_vanishes eq gap x hx ξ hn)
  intro x hx
  obtain ⟨C,R,hC⟩ := bound x hx
  have h1 := hr.2.2.2 1 Nat.one_pos
  rw [Nat.cast_one] at h1
  obtain ⟨D,_,hD⟩ := KernelLimit.symbol_bound (U := W) ha.2
    (singleton_subset_iff.mpr hx) isCompact_singleton
  obtain ⟨F,_,hF⟩ := KernelLimit.symbol_bound (U := W) h1
    (singleton_subset_iff.mpr hx) isCompact_singleton
  obtain ⟨S,hs⟩ := hr.2.1.2.2
  refine ⟨C+D+F,max R S,fun ξ hξ => ?_⟩
  have ea := hD x rfl ξ
  have eb := hF x rfl ξ
  simp only [remainderSym,Finset.sum_range_one,hs ξ (max_lt_iff.mp hξ).2,one_mul] at eb
  rw [Pi.sub_apply,add_mul,add_mul]
  have e : d (x,ξ) - r 0 (x,ξ) = (d (x,ξ) - u (x,ξ)) +
      (u - a) (x,ξ) + (a (x,ξ) - r 0 (x,ξ)) := by simp only [Pi.sub_apply]; abel
  rw [e]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ea)) eb
  rw [norm_sub_rev]
  exact hC ξ (max_lt_iff.mp hξ).1

def diagonal (q : Amplitude n) : Sym n := fun z => q (z.1,z.1,z.2)

lemma Expansion.leading (h : Expansion I U m p χ b) (μ : Measure G) [IsFiniteMeasure μ] :
    HomogeneousOn U m (diagonal (mean μ (b 0))) ∧
    ∀ x ∈ U, ∃ C R : ℝ, ∀ ξ, R < ‖ξ‖ →
      ‖diagonal (mean μ p) (x,ξ) - diagonal (mean μ (b 0)) (x,ξ)‖ ≤ C * rho ξ ^ (m-1) := by
  constructor
  · intro x hx ξ hn t ht
    unfold diagonal mean
    simp_rw [h.homogeneous 0 _ x hx x hx ξ hn t ht,Nat.cast_zero,sub_zero,integral_smul]
  intro x hx
  have h1 := (h.rest 1 Nat.one_pos).integrate μ
  obtain ⟨C,_,hc⟩ := h1.2.2 {x} (singleton_subset_iff.mpr hx) isCompact_singleton
    {x} (singleton_subset_iff.mpr hx) isCompact_singleton 0 0 0
  have emp : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
  obtain ⟨R,hr⟩ := h.cutoff.2.2
  refine ⟨C,max R 0,fun ξ hξ => ?_⟩
  have hn := norm_pos_iff.mp (max_lt_iff.mp hξ).2
  have i : Integrable (fun g => p g (x,x,ξ)) μ := h.smooth.integrable ⟨hx,hx,trivial⟩
  have j : Integrable (fun g => b 0 g (x,x,ξ)) μ := (h.regular 0).integrable ⟨hx,hx,hn⟩
  simpa only [emp,List.map_nil,List.nil_append,partials,List.foldr_nil,Pi.zero_apply,
    Finset.sum_const_zero,Nat.cast_zero,sub_zero,Nat.cast_one,diagonal,mean,residual,
    Finset.sum_range_one,hr ξ (max_lt_iff.mp hξ).1,one_mul,integral_sub i j]
    using hc x rfl x rfl ξ

theorem Expansion.kernel (h : Expansion I U m p χ b) (μ : Measure G) [IsFiniteMeasure μ]
    {K : G → Kernel U} (hk : ∀ g, IsAmplitudeKernel (p g) (K g)) :
    ∃ R : Kernel U, (∀ φ, Integrable (fun g => K g φ) μ ∧ R φ = ∫ g, K g φ ∂μ) ∧
      IsClassicalPsi m R ∧ ∀ x ∈ U, ∀ ξ, ξ ≠ 0 →
      PrincipalAt R m x ξ (∫ g, b 0 g (x,x,ξ) ∂μ) := by
  have ha := h.toFamily.integrate μ
  obtain ⟨R,hr,_⟩ := distributionLimit (U := U) ha
  obtain ⟨k,hk1,hk2,_⟩ := KernelLimit.regular ha hr
  have loc (x) (hx : x ∈ U) : ∃ (W : Opens (E n)) (a : Sym n), x ∈ W ∧
      HasLocalLeftSymbol W m R a ∧ PrincipalHomogeneous W m a (diagonal (mean μ (b 0))) := by
    obtain ⟨C,hc,hi,hs⟩ := exists_compact_between (isCompact_singleton (x := x))
      U.isOpen (singleton_subset_iff.mpr hx)
    let W : Opens (E n) := ⟨interior C,isOpen_interior⟩
    have hw : closure (W : Set (E n)) ⊆ C := closure_minimal interior_subset hc.isClosed
    obtain ⟨a,hl,hd,cl⟩ := local_left_of_amplitude (tensorDetermines n) ha hr
      (W := W) (hc.of_isClosed_subset isClosed_closure hw) (hw.trans hs)
      (diagonal (mean μ p)) (fun _ _ _ => rfl)
    have sub : W ≤ U := interior_subset.trans hs
    obtain ⟨hom,bd⟩ := h.leading μ
    exact ⟨W,a,hi rfl,hl,identify (fun y hy => hom y (sub hy))
      (fun y hy => bd y (sub hy)) hd (cl (h.integrate μ))⟩
  refine ⟨R,h.toFamily.pairing μ hk hr,⟨⟨⟨k,hk1,hk2⟩,?_⟩,?_⟩,?_⟩
  · exact fun x hx => ⟨U,hx,R,⟨le_rfl,fun _ => rfl⟩,_,ha,hr⟩
  · intro x hx
    obtain ⟨W,a,hw,hl,θ,r,hc,_⟩ := loc x hx
    exact ⟨W,hw,a,hl,θ,r,hc⟩
  · intro x hx ξ _
    obtain ⟨W,a,hw,hl,hp⟩ := loc x hx
    exact ⟨W,a,_,hw,hl,hp,rfl⟩

lemma smoothPairing {s : Set (E n × E n)} (_hs : IsOpen s)
    {r : G → E n × E n → ℂ} (h : Smooth I s r)
    (μ : Measure G) [IsFiniteMeasure μ] {V : Opens (E n × E n)}
    (φ : TestFunction V ℂ ⊤) (hφ : tsupport φ ⊆ s) :
    Integrable (fun g => ∫ z, r g z * φ z) μ ∧
    (∫ z, mean μ r z * φ z) = ∫ g, ∫ z, r g z * φ z ∂volume ∂μ := by
  let f := fun g z => r g z * φ z
  have c : Continuous (Function.uncurry f) := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w.2 ∈ tsupport φ
    · exact (h _ _ (hφ hw)).continuousAt.mul (φ.continuous.comp continuous_snd).continuousAt
    · apply (continuousAt_const (x := w) (y := (0:ℂ))).congr
      filter_upwards [continuousAt_snd.eventually ((isClosed_tsupport φ).isOpen_compl.mem_nhds hw)]
        with z hz
      simp [Function.uncurry,f,image_eq_zero_of_notMem_tsupport hz]
  have hi : Integrable (Function.uncurry f) (μ.prod volume) := by
    apply c.integrable_of_hasCompactSupport
    apply (isCompact_univ.prod φ.hasCompactSupport).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_univ.prod (isClosed_tsupport φ))
    intro z hz
    exact ⟨trivial,subset_tsupport φ (right_ne_zero_of_mul hz)⟩
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi]
  simp only [mean,f,integral_mul_const]

lemma smoothDistribution {V : Opens (E n × E n)}
    {r : E n × E n → ℂ} (h : ContDiffOn ℝ ∞ r (V : Set _)) :
    ∃ L : TestFunction V ℂ ⊤ →L[ℂ] ℂ, ∀ φ, L φ = ∫ z, r z * φ z := by
  refine ⟨TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume r,fun φ => ?_⟩
  rw [TestFunction.integralAgainstBilinCLM_eq_integral
    (h.continuousOn.locallyIntegrableOn V.isOpen.measurableSet)]
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

lemma dirac_eval {g : G} {f : G → ℂ} (h : Integrable f (Measure.dirac g)) :
    ∫ t, f t ∂Measure.dirac g = f g := by
  have hm := h.aestronglyMeasurable
  rw [integral_congr_ae hm.ae_eq_mk,integral_dirac' _ _ hm.stronglyMeasurable_mk]
  by_contra hn
  have hh := ae_iff.mp hm.ae_eq_mk
  rw [Measure.dirac_apply_of_mem (show g ∈ {x | ¬ f x = hm.mk f x} from Ne.symm hn)] at hh
  exact one_ne_zero hh

lemma Expansion.integrates (h : Expansion I U m p χ b) (μ : Measure G) [IsFiniteMeasure μ]
    {K : G → Kernel U} (hk : ∀ g, IsAmplitudeKernel (p g) (K g)) :
    IntegratesClassically μ m K := by
  obtain ⟨R,hr,hc,hp⟩ := h.kernel μ hk
  refine ⟨R,hr,hc,fun x hx ξ hn => ⟨_,(h.regular 0).integrable
    (x := (x,x,ξ)) ⟨hx,hx,hn⟩,?_,hp x hx ξ hn⟩⟩
  intro g
  obtain ⟨S,hs,_,he⟩ := h.kernel (Measure.dirac g) hk
  have e : S = K g := ContinuousLinearMap.ext fun φ => by
    rw [(hs φ).2,dirac_eval (hs φ).1]
  have h0 := he x hx ξ hn
  rw [e,dirac_eval ((h.regular 0).integrable
    (μ := Measure.dirac g) (x := (x,x,ξ)) ⟨hx,hx,hn⟩)] at h0
  exact h0

lemma smoothIntegral {V : Opens (E n × E n)} {K : G → TestFunction V ℂ ⊤ →L[ℂ] ℂ}
    {r : G → E n × E n → ℂ} (h : Smooth I (V : Set _) r)
    (he : ∀ g φ, K g φ = ∫ z, r g z * φ z)
    (μ : Measure G) [IsFiniteMeasure μ] :
    ∃ R, IntegralKernel μ K R ∧ ∀ φ, R φ = ∫ z, mean μ r z * φ z := by
  obtain ⟨R,hr⟩ := smoothDistribution (V := V) (h.integral (μ := μ) V.isOpen)
  refine ⟨R,fun φ => ?_,hr⟩
  simp_rw [he,hr]
  exact smoothPairing V.isOpen h μ φ φ.tsupport_subset

lemma smoothClassicalIntegral {K : G → Kernel U}
    {r : G → E n × E n → ℂ} (h : Smooth I (kernelDomain U : Set _) r)
    (he : ∀ g φ, K g φ = kernelPairing (r g) φ)
    (μ : Measure G) [IsFiniteMeasure μ] (m : ℝ) : IntegratesClassically μ m K := by
  obtain ⟨R,hr,e⟩ := smoothIntegral (K := K) (V := kernelDomain U) h he μ
  have hs : IsSmoothingKernel (U := U) R := ⟨_,h.integral (μ := μ) (kernelDomain U).isOpen,e⟩
  have hk (g : G) : IsSmoothingKernel (K g) := ⟨_,h.slice g,he g⟩
  obtain ⟨hc,hz⟩ := Bolker.smooth_classical hs m
  refine ⟨R,hr,hc,fun x hx ξ _ => ⟨fun _ => 0,integrable_const _,fun g =>
    (Bolker.smooth_classical (hk g) m).2 (x,ξ) hx,?_⟩⟩
  rw [integral_zero]
  exact hz (x,ξ) hx



lemma liftLeft {V W : Opens (E n)} {a : Sym n} {K : Kernel U} {h : V ≤ U}
    (hl : HasLocalLeftSymbol W m (restrictK K h) a) : HasLocalLeftSymbol W m K a := by
  obtain ⟨T,⟨hw,e⟩,ht⟩ := hl
  exact ⟨T,⟨hw.trans h,fun φ => by rw [← e,restrictK_apply]; rfl⟩,ht⟩

lemma liftPrincipal {V : Opens (E n)} {x ξ : E n} {c : ℂ} {K : Kernel U} {h : V ≤ U}
    (hc : PrincipalAt (restrictK K h) m x ξ c) : PrincipalAt K m x ξ c := by
  obtain ⟨W,a,b,hx,ha,hb,e⟩ := hc
  exact ⟨W,a,b,hx,liftLeft ha,hb,e⟩

lemma localIntegral {K : G → Kernel U} {R : Kernel U}
    (he : IntegralKernel (V := kernelDomain U) μ K R)
    (ho : SmoothOffDiagonal R)
    (hl : ∀ x ∈ U, ∃ (V : Opens (E n)) (h : V ≤ U), x ∈ V ∧
      IntegratesClassically μ m (fun g => restrictK (K g) h)) :
    IntegratesClassically μ m K := by
  choose V h hv T ht hc hp using hl
  have eq : T = fun x hx => restrictK R (h x hx) := by
    funext x hx
    apply ContinuousLinearMap.ext
    intro φ
    rw [(ht x hx φ).2,restrictK_apply,(he _).2]
    simp_rw [restrictK_apply]
  rw [eq] at hc hp
  have left (x) (hx : x ∈ U) : ∃ W : Opens (E n), x ∈ W ∧ ∃ a,
      HasLocalLeftSymbol W m R a ∧ ClassicalSymbol W m a := by
    obtain ⟨W,hw,a,ha,hb⟩ := (hc x hx).2 x (hv x hx)
    exact ⟨W,hw,a,liftLeft ha,hb⟩
  refine ⟨R,he,⟨psi_of_left ho ?_,left⟩,?_⟩
  · intro x hx
    obtain ⟨W,hw,a,ha,_⟩ := left x hx
    exact ⟨W,a,hw,ha⟩
  intro x hx ξ hn
  obtain ⟨c,hc',ha,hb⟩ := hp x hx x (hv x hx) ξ hn
  exact ⟨c,hc',fun g => liftPrincipal (ha g),liftPrincipal hb⟩

lemma sumIntegral {ι : Type} [Fintype ι] {K : ι → G → Kernel U}
    (hc : ∀ i g, IsClassicalPsi 0 (K i g))
    (h : ∀ i, IntegratesClassically μ 0 (K i)) :
    IntegratesClassically μ 0 (fun g => ∑ i, K i g) := by
  choose T ht hcl hp using h
  obtain ⟨hT,hpT⟩ := Excision.KernelTransfer.sum_entry hcl
  refine ⟨∑ i, T i,?_,hT,?_⟩
  · intro φ
    simp only [sum_apply]
    refine ⟨integrable_finsetSum _ fun i _ => (ht i φ).1,?_⟩
    rw [integral_finsetSum _ (fun i _ => (ht i φ).1)]
    exact Finset.sum_congr rfl fun i _ => (ht i φ).2
  intro x hx ξ hn
  choose c hi he hpr using fun i => hp i x hx ξ hn
  refine ⟨fun g => ∑ i, c i g,integrable_finsetSum _ fun i _ => hi i,?_,?_⟩
  · intro g
    exact (Excision.KernelTransfer.sum_entry (fun i => hc i g)).2 x hx ξ hn
      (fun i => c i g) (fun i => he i g)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact hpT x hx ξ hn _ hpr

lemma IntegratesClassically.restrict {K : G → Kernel U} (hk : IntegratesClassically μ m K)
    {V : Opens (E n)} (h : V ≤ U) :
    IntegratesClassically μ m (fun g => restrictK (K g) h) := by
  obtain ⟨R,he,hc,hp⟩ := hk
  refine ⟨restrictK R h,fun φ => ?_,classical_restrict hc h,fun x hx ξ hn => ?_⟩
  · simp only [restrictK_apply]
    exact he _
  obtain ⟨c,hi,ha,hb⟩ := hp x (h hx) ξ hn
  exact ⟨c,hi,fun g => principal_restrict (ha g) h hx,principal_restrict hb h hx⟩

open P102.U4 (SmoothChart)
variable {O : Set G} {X : Opens (E n)} {F R : G → E n → E n} {c d : G → E n → ℂ}
  {g₀ : G} {x₀ : E n}

lemma fixedSlice {f : G → E n → W} {g : G}
    (h : ∀ x ∈ X, ContMDiffAt (I.prod 𝓘(ℝ,E n)) 𝓘(ℝ,W) ∞
      (fun z : G × E n => f z.1 z.2) (g,x)) : ContDiffOn ℝ ∞ (f g) X :=
  fun x hx => (contMDiffAt_iff_contDiffAt.mp
    ((h x hx).comp x (f := fun y => (g,y)) (contMDiffAt_const.prodMk contMDiffAt_id))).contDiffWithinAt

namespace Coordinates
variable (h : Coordinates I O X U F R c d) {g : G} (hg : g ∈ O)
include h hg

lemma image_open {V : Opens (E n)} (hv : V ≤ X) : IsOpen (F g '' (V : Set _)) := by
  let Y : Opens (E n) := ⟨_,h.imageOpen g hg⟩
  have hr : ContDiffOn ℝ ∞ (R g) Y :=
    fixedSlice (X := Y) (f := R) (h.backward g hg)
  rw [show F g '' (V : Set _) = (Y : Set _) ∩ R g ⁻¹' (V : Set _) by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hv hx,rfl⟩,show R g (F g x) ∈ V by rw [h.inverse g hg (hv hx)]; exact hx⟩
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      change R g (F g x) ∈ V at hy
      rw [h.inverse g hg hx] at hy
      exact ⟨x,hy,rfl⟩]
  exact hr.continuousOn.isOpen_inter_preimage Y.isOpen V.isOpen

def chart {V : Opens (E n)} (hv : V ≤ X) :
    SmoothChart ⟨_,h.image_open hg hv⟩ V where
  toFun := F g
  invFun := R g
  mapsTo := fun x hx => ⟨x,hx,rfl⟩
  inv_mapsTo := by
    rintro _ ⟨x,hx,rfl⟩
    rw [h.inverse g hg (hv hx)]
    exact hx
  left_inv := fun _ hx => h.inverse g hg (hv hx)
  right_inv := by
    rintro _ ⟨x,hx,rfl⟩
    rw [h.inverse g hg (hv hx)]
  smooth := (fixedSlice (X := X) (f := F) (h.forward g hg)).mono hv
  inv_smooth := fixedSlice (X := ⟨_,h.image_open hg hv⟩) (f := R)
    fun y hy => h.backward g hg y (image_mono hv hy)

end Coordinates

lemma Coordinates.patch (h : Coordinates I O X U F R c d) (ho : IsOpen O)
    (hg : g₀ ∈ O) (hx : x₀ ∈ X) {Y : Opens (E n)} (hy : F g₀ x₀ ∈ Y) :
    ∃ (P : Set G) (V : Opens (E n)), IsOpen P ∧ g₀ ∈ P ∧ P ⊆ O ∧ x₀ ∈ V ∧ V ≤ X ∧
      ∀ g ∈ P, MapsTo (F g) V Y ∧ Coordinate.Patch V (F g) := by
  have hn : (fderiv ℝ (F g₀) x₀).det ≠ 0 :=
    (h.chart hg (V := X) le_rfl).symm.inv_det_ne_zero hx
  let A := fderiv ℝ (F g₀) x₀
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    (ContinuousLinearMap.continuous_det.continuousAt (x := A)) _ (abs_pos.mpr hn)
  have hf := h.forward g₀ hg x₀ hx
  have hc : ContinuousAt (fun z : G × E n => fderiv ℝ (F z.1) z.2) (g₀,x₀) := by
    have hh := ContMDiffAt.mfderiv (fun (z : G × E n) t => F z.1 t) Prod.snd
      (hf.comp ((g₀,x₀),x₀)
        ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd))
      (contMDiffAt_snd (n := ∞)) (by simp)
    simp only [mfderiv_eq_fderiv] at hh
    rw [← inTangentCoordinates_model_space (I := 𝓘(ℝ,E n)) (I' := 𝓘(ℝ,E n))
      Prod.snd (fun z : G × E n => F z.1 z.2) (fun z : G × E n => fderiv ℝ (F z.1) z.2) (g₀,x₀)]
    exact hh.continuousAt
  obtain ⟨P,B,hP,hgP,hB,hxB,sub⟩ := mem_nhds_prod_iff'.mp
    (inter_mem ((ho.prod X.isOpen).mem_nhds (x := (g₀,x₀)) ⟨hg,hx⟩)
      (inter_mem (hf.continuousAt.preimage_mem_nhds (Y.isOpen.mem_nhds hy))
        (hc.preimage_mem_nhds (Metric.ball_mem_nhds A (half_pos hδ)))))
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds hxB)
  have hs : Metric.ball x₀ r ⊆ X := fun x h' => (sub (a := (g₀,x)) ⟨hgP,hrB h'⟩).1.2
  have hv := convex_ball x₀ r
  refine ⟨P,⟨Metric.ball x₀ r,Metric.isOpen_ball⟩,hP,hgP,
    fun g hp => (sub (a := (g,x₀)) ⟨hp,hxB⟩).1.1,Metric.mem_ball_self hr,hs,?_⟩
  intro g hp
  have hgo := (sub (a := (g,x₀)) ⟨hp,hxB⟩).1.1
  have hsmooth := (fixedSlice (X := X) (f := F) (h.forward g hgo)).mono hs
  refine ⟨fun x h' => (sub (a := (g,x)) ⟨hp,hrB h'⟩).2.1,hv,hsmooth,?_⟩
  intro z hz
  have path := Coordinate.df_path Metric.isOpen_ball hv hsmooth (z := z) hz
  have hb : dist (Coordinate.meanDF (F g) z) A < δ := by
    rw [dist_eq_norm]
    have he := intervalIntegral.integral_sub (path.intervalIntegrable (μ := volume))
      (intervalIntegrable_const (c := A))
    simp only [intervalIntegral.integral_const,sub_zero,one_smul] at he
    unfold Coordinate.meanDF
    rw [← he]
    apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ / 2) ?_)
    · simpa using half_lt_self hδ
    intro t ht
    rw [← dist_eq_norm]
    exact le_of_lt (sub (a := (g,z.2 + t • (z.1 - z.2)))
      ⟨hp,hrB (Coordinate.segment_mem hv (z := z) hz (uIoc_subset_uIcc ht))⟩).2.2
  have ha := hd hb
  intro he
  simp [he,A] at ha

lemma Coordinates.exists_pullback (h : Coordinates I O X U F R c d)
    {V : Opens (E n)} (hv : V ≤ X) (J : Kernel U) (ρ : G → ℂ) :
    ∃ K : G → Kernel V, WeightedPullback J O F R c d ρ K := by
  classical
  have aux (g : G) (hg : g ∈ O) : ∃ K : Kernel V, ∀ φ : KernelTest V, ∃ ψ : KernelTest U,
      (⇑ψ = ((F g '' (V : Set _)) ×ˢ (F g '' (V : Set _))).indicator (fun z =>
        ρ g * c g (R g z.1) * d g (R g z.2) * (absJacobian (R g) z.1 : ℂ) *
          φ (R g z.1, R g z.2))) ∧ K φ = J ψ := by
    let Y : Opens (E n) := ⟨_,h.image_open hg hv⟩
    let T : SmoothChart Y V := h.chart hg hv
    have hy : Y ≤ U := image_subset_iff.mpr (fun _ hx => h.maps g hg (hv hx))
    let r := fun z : E n × E n =>
      ρ g * c g (T.invFun z.1) * d g (T.invFun z.2) * (T.inverseJacobian z.1 : ℂ)
    have hc := (fixedSlice (X := X) (f := c) (h.output g hg)).mono hv
    have hd := (fixedSlice (X := X) (f := d) (h.input g hg)).mono hv
    have hr : ContDiffOn ℝ ∞ r (kernelDomain Y) :=
      ((contDiffOn_const.mul ((hc.comp T.inv_smooth T.inv_mapsTo).comp
        contDiffOn_fst (fun _ hz => hz.1))).mul ((hd.comp T.inv_smooth T.inv_mapsTo).comp
        contDiffOn_snd (fun _ hz => hz.2))).mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
          (T.inverseJacobian_smooth.comp contDiffOn_fst (fun _ hz => hz.1)))
    refine ⟨(restrictK J hy).comp (moveCLM T hr),fun φ =>
      ⟨extendKernelTest hy (moveCLM T hr φ),rfl,?_⟩⟩
    exact restrictK_apply J hy _
  choose K hk using aux
  refine ⟨fun g => if hg : g ∈ O then K g hg else 0,fun g hg => dite_eq_right hg,fun g hg => ?_⟩
  simp only [dite_eq_left hg]
  exact hk g hg

lemma WeightedPullback.restrict {V W : Opens (E n)} {K : G → Kernel V} {ρ : G → ℂ}
    {J : Kernel U} (hk : WeightedPullback J O F R c d ρ K)
    (h : Coordinates I O X U F R c d) (hv : V ≤ X) (hw : W ≤ V) :
    WeightedPullback J O F R c d ρ (fun g => restrictK (K g) hw) := by
  refine ⟨fun g hg => ?_,fun g hg φ => ?_⟩
  · simp only [hk.1 g hg]
    exact ContinuousLinearMap.ext fun _ => rfl
  obtain ⟨ψ,e,he⟩ := hk.2 g hg (extendKernelTest hw φ)
  refine ⟨ψ,?_,(restrictK_apply _ _ _).trans he⟩
  rw [e]
  funext z
  have sub := image_mono (f := F g) hw
  by_cases hz : z ∈ (F g '' (W : Set _)) ×ˢ (F g '' (W : Set _))
  · rw [indicator_of_mem (prod_mono sub sub hz),indicator_of_mem hz]
    rfl
  rw [indicator_of_notMem hz]
  by_cases hy : z ∈ (F g '' (V : Set _)) ×ˢ (F g '' (V : Set _))
  · rw [indicator_of_mem hy]
    apply mul_eq_zero_of_right
    change φ (R g z.1,R g z.2) = 0
    apply TestFunction.zero_on_compl
    intro hm
    have inv (x) (hx : x ∈ F g '' (V : Set _)) : F g (R g x) = x := by
      obtain ⟨y,hy,rfl⟩ := hx
      rw [h.inverse g hg (hv hy)]
    exact hz ⟨⟨_,hm.1,inv _ hy.1⟩,⟨_,hm.2,inv _ hy.2⟩⟩
  exact indicator_of_notMem hy _

/-- On compact base sets only the tail of the frequency variable requires
symbol estimates. Joint smoothness controls the remaining compact cylinder. -/
lemma Family.of_high {q : G → Amplitude n} (hq : Family I U m q)
    (hp : Smooth I (Coordinate.domain U) p)
    (tail : ∀ K ⊆ (U : Set _), IsCompact K → ∀ L ⊆ (U : Set _), IsCompact L →
      ∃ M : ℝ, ∀ g x, x ∈ K → ∀ y ∈ L, ∀ ξ : E n, M < ‖ξ‖ →
        p g =ᶠ[𝓝 (x,y,ξ)] q g) : Family I U m p := by
  refine ⟨hp,?_⟩
  intro K hs hk L ht hl α γ β
  obtain ⟨M,hM⟩ := tail K hs hk L ht hl
  obtain ⟨C,hC,hb⟩ := hq.bound K hs hk L ht hl α γ β
  let l := (coords α).map (fun v => (v,(0 : E n),(0 : E n))) ++
    (coords γ).map (fun v => ((0 : E n),v,(0 : E n))) ++
    (coords β).map (fun v => ((0 : E n),(0 : E n),v))
  let s := m - Bookkeeping.degree β
  let Z := (univ : Set G) ×ˢ K ×ˢ L ×ˢ Metric.closedBall (0 : E n) M
  have hz : IsCompact Z := isCompact_univ.prod (hk.prod (hl.prod (isCompact_closedBall _ _)))
  have hc : ContinuousOn (fun z : G × Coordinate.Arg n => partials l (p z.1) z.2) Z :=
    fun z h => (hp.words l z.1 z.2 ⟨hs h.2.1,ht h.2.2.1,trivial⟩).continuousAt.continuousWithinAt
  have hw : Continuous (fun z : G × Coordinate.Arg n => rho z.2.2.2 ^ s) := by
    have hρ : Continuous (fun z : G × Coordinate.Arg n => rho z.2.2.2) := by unfold rho; fun_prop
    exact hρ.rpow_const fun _ => Or.inl (rho_pos _).ne'
  obtain ⟨D,hd⟩ := hz.exists_bound_of_continuousOn
    (hc.norm.div hw.continuousOn (fun z _ => (Real.rpow_pos_of_pos (rho_pos z.2.2.2) s).ne'))
  refine ⟨max C D,hC.trans (le_max_left _ _),fun g x hx y hy ξ => ?_⟩
  have hpos := Real.rpow_pos_of_pos (rho_pos ξ) s
  rw [← div_le_iff₀ hpos]
  by_cases hr : M < ‖ξ‖
  · rw [AmplitudeReduction.partials_congr (hM g x hx y hy ξ hr)]
    exact le_max_of_le_left ((div_le_iff₀ hpos).mpr (hb g x hx y hy ξ))
  exact le_max_of_le_right ((le_abs_self _).trans (hd (g,x,y,ξ)
    ⟨trivial,hx,hy,by simpa [Metric.mem_closedBall] using le_of_not_gt hr⟩))
open Coordinate (jac transport original Patch)

def inputFactor (f : E n → E n) (u : Base n → ℂ) (z : Base n) : ℂ :=
  u z * (jac false f z : ℂ)

def symbolInput (f : E n → E n) (u : Base n → ℂ) (a : Sym n) (z : Base n) (ξ : E n) :=
  inputFactor f u z * a (f z.1,ξ)

def smoothInput (f : E n → E n) (u k : Base n → ℂ) (z : Base n) :=
  inputFactor f u z * k (f z.1,f z.2)

def testFactor {Y V : Opens (E n)} (T : SmoothChart Y V) (u : Base n → ℂ) (z : Base n) :=
  u (squareMap T.symm z) * (invDensity T false z : ℂ)

lemma inputPair {Y V : Opens (E n)} (T : SmoothChart Y V) (u k : Base n → ℂ)
    (φ : KernelTest V) (ψ : KernelTest Y) (e : ⇑ψ = move T (testFactor T u) φ) :
    kernelPairing k ψ = kernelPairing (smoothInput T.toFun u k) φ := by
  rw [moved_pair T _ k φ ψ e]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  by_cases hz : z ∈ kernelDomain V
  · unfold smoothInput inputFactor testFactor
    dsimp only
    rw [square_left (F := T) hz,← density_cancel T false hz,Complex.ofReal_mul]
    change _ * k (T.toFun z.1,T.toFun z.2) * _ * _ = _
    ring
  · simp [TestFunction.zero_on_compl φ hz]

lemma original_eq (f : E n → E n) (u : Base n → ℂ) (a : Sym n) (χ : E n → ℂ) (ε : ℝ) :
    original f (symbolInput f u a) χ ε =
      smoothInput f u (cutoffKernel (KernelLimit.left a) χ ε) := by
  funext z
  unfold original smoothInput cutoffKernel KernelLimit.left inverseFourier symbolInput
  dsimp only
  rw [← mul_assoc, mul_comm (inputFactor f u z),mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  ring

lemma symbolPair {Y V W : Opens (E n)} (T : SmoothChart Y V) (u : Base n → ℂ)
    (h : Patch V T.toFun) (hy : Y ≤ W)
    {a : Sym n} {A : Kernel W} (ha : IsAmplitudeKernel (KernelLimit.left a) A)
    {B : Kernel V} (hb : IsAmplitudeKernel (transport T.toFun (symbolInput T.toFun u a)) B)
    (hp : IsAmplitude V 0 (transport T.toFun (symbolInput T.toFun u a)))
    (φ : KernelTest V) (ψ : KernelTest Y) (e : ⇑ψ = move T (testFactor T u) φ) :
    A (extendKernelTest hy ψ) = B φ := by
  obtain ⟨χ,hχ⟩ := KernelLimit.exists_cutoff n
  obtain ⟨Q,hQ,lim⟩ := Coordinate.controlled_limit h hp
  have eq := tendsto_nhds_unique (hQ χ hχ φ) (hb χ hχ φ)
  refine Eq.trans ?_ eq
  apply tendsto_nhds_unique (ha χ hχ (extendKernelTest hy ψ))
  apply (lim χ hχ φ).1.congr'
  filter_upwards with ε
  rw [original_eq]
  exact (inputPair T u _ φ ψ e).symm

def weight (ρ : G → ℂ) (c d : G → E n → ℂ) (g : G) (z : Base n) :=
  ρ g * c g z.1 * d g z.2

def pulled (F : G → E n → E n) (u : G → Base n → ℂ) (a : Sym n) (g : G) :=
  transport (F g) (symbolInput (F g) (u g) a)

lemma splitPair {V W : Opens (E n)} (h : Coordinates I O X U F R c d) (hv : V ≤ X)
    {ρ : G → ℂ} {J : Kernel U} {K : G → Kernel V} (hk : WeightedPullback J O F R c d ρ K)
    {L A : Kernel W} (hl : KernelRestriction J L)
    {a : Sym n} (ha : IsAmplitudeKernel (KernelLimit.left a) A)
    {k : Base n → ℂ} (he : ∀ φ, (L-A) φ = kernelPairing k φ)
    {g : G} (hg : g ∈ O) (hw : MapsTo (F g) V W) (hpatch : Patch V (F g))
    {B : Kernel V} (hb : IsAmplitudeKernel (pulled F (weight ρ c d) a g) B)
    (hp : IsAmplitude V 0 (pulled F (weight ρ c d) a g)) (φ : KernelTest V) :
    K g φ = B φ + kernelPairing (smoothInput (F g) (weight ρ c d g) k) φ := by
  obtain ⟨hwU,el⟩ := hl
  obtain ⟨ψ,e,eq⟩ := hk.2 g hg φ
  let Y : Opens (E n) := ⟨_,h.image_open hg hv⟩
  let T : SmoothChart Y V := h.chart hg hv
  have hy : Y ≤ W := image_subset_iff.mpr hw
  have em : ⇑ψ = move T (testFactor T (weight ρ c d g)) φ := e
  have hs : tsupport ψ ⊆ kernelDomain Y := by
    rw [em]
    exact (move_support T _ φ).trans (image_subset_iff.mpr fun _ hz => square_mem (φ.tsupport_subset hz))
  let θ : KernelTest Y := ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,hs⟩
  have et : ⇑θ = move T (testFactor T (weight ρ c d g)) φ := em
  have eL : J ψ = L (extendKernelTest hy θ) := el (extendKernelTest hy θ)
  have eA := symbolPair T _ hpatch hy ha hb hp φ θ et
  have ek : (L-A) (extendKernelTest hy θ) =
      kernelPairing (smoothInput (F g) (weight ρ c d g) k) φ :=
    (he _).trans (inputPair T _ k φ θ et)
  rw [sub_apply,eA] at ek
  rw [eq,eL,← ek,add_sub_cancel]

lemma Expansion.classicalSlice (h : Expansion I U m p χ b)
    {K : G → Kernel U} (hk : ∀ g, IsAmplitudeKernel (p g) (K g)) (g : G) :
    IsClassicalPsi m (K g) := by
  obtain ⟨S,hs,hc,_⟩ := h.kernel (Measure.dirac g) hk
  have e : S = K g := ContinuousLinearMap.ext fun φ => by
    rw [(hs φ).2,dirac_eval (hs φ).1]
  exact e ▸ hc

lemma joinKernels {K B : G → Kernel U} {r : G → Base n → ℂ}
    (h : Expansion I U 0 p χ b) (hb : ∀ g, IsAmplitudeKernel (p g) (B g))
    (hr : Smooth I (kernelDomain U : Set _) r)
    (e : ∀ g φ, K g φ = B g φ + kernelPairing (r g) φ)
    (μ : Measure G) [IsFiniteMeasure μ] :
    (∀ g, IsClassicalPsi 0 (K g)) ∧ IntegratesClassically μ 0 K := by
  let C := fun g => K g - B g
  have he (g) (φ) : C g φ = kernelPairing (r g) φ := by
    simp [C,e]
  have hc (g) : IsClassicalPsi 0 (C g) :=
    (Bolker.smooth_classical (K := C g) ⟨_,hr.slice g,he g⟩ 0).1
  let L : Bool → G → Kernel U := fun i => if i then B else C
  have hl : ∀ i g, IsClassicalPsi 0 (L i g) := by
    rintro (_|_) g
    · exact hc g
    · exact h.classicalSlice hb g
  have hi : ∀ i, IntegratesClassically μ 0 (L i) := by
    rintro (_|_)
    · exact smoothClassicalIntegral (K := C) hr he μ 0
    · exact h.integrates μ hb
  have eq : (fun g => ∑ i, L i g) = K := by
    funext g
    simp [L,C]
  exact eq ▸ (show (∀ g, IsClassicalPsi 0 (∑ i, L i g)) ∧
    IntegratesClassically μ 0 (fun g => ∑ i, L i g) from
    ⟨fun g => (Excision.KernelTransfer.sum_entry (fun i => hl i g)).1,sumIntegral hl hi⟩)

lemma WeightedPullback.zero {V : Opens (E n)} {K : G → Kernel V} {ρ : G → ℂ}
    {J : Kernel U} (hk : WeightedPullback J O F R c d ρ K) {g : G} (hz : ρ g = 0) :
    K g = 0 := by
  by_cases hg : g ∈ O
  · apply ContinuousLinearMap.ext
    intro φ
    obtain ⟨ψ,e,he⟩ := hk.2 g hg φ
    have ep : ψ = 0 := by
      apply TestFunction.ext
      intro z
      rw [e]
      simp [hz]
    rw [he,ep,map_zero]
    rfl
  exact hk.1 _ hg

lemma assemble {V W : Opens (E n)} (h : Coordinates I O X U F R c d) (hv : V ≤ X)
    {ρ : G → ℂ} {J : Kernel U} {K : G → Kernel V} (hk : WeightedPullback J O F R c d ρ K)
    {L A : Kernel W} (hl : KernelRestriction J L)
    {a : Sym n} (ha : IsAmplitudeKernel (KernelLimit.left a) A)
    {k : Base n → ℂ} (he : ∀ φ, (L-A) φ = kernelPairing k φ)
    (hg : ∀ g ∈ tsupport ρ, g ∈ O ∧ MapsTo (F g) V W ∧ Patch V (F g))
    (hex : Expansion I V 0 (pulled F (weight ρ c d) a) χ b)
    (hs : Smooth I (kernelDomain V : Set _)
      (fun g => smoothInput (F g) (weight ρ c d g) k))
    (μ : Measure G) [IsFiniteMeasure μ] :
    (∀ g, IsClassicalPsi 0 (K g)) ∧ IntegratesClassically μ 0 K := by
  choose B hb _ using fun g => distributionLimit (U := V) (hex.toFamily.slice g)
  refine joinKernels hex hb hs (fun g φ => ?_) μ
  by_cases ht : g ∈ tsupport ρ
  · obtain ⟨ho,hw,hp⟩ := hg g ht
    exact splitPair h hv hk hl ha he ho hw hp (hb g) (hex.toFamily.slice g) φ
  have hz := image_eq_zero_of_notMem_tsupport ht
  obtain ⟨θ,hθ⟩ := KernelLimit.exists_cutoff n
  have hzero : B g φ = 0 := by
    apply tendsto_nhds_unique (hb g θ hθ φ)
    simpa [cutoffKernel,pulled,transport,symbolInput,inputFactor,weight,hz,
      inverseFourier,kernelPairing] using
      (tendsto_const_nhds (x := (0 : ℂ)) (f := 𝓝[>] (0 : ℝ)))
  simp [hk.zero hz,hzero,kernelPairing,smoothInput,inputFactor,weight,hz]

open private smoothMul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules

lemma Coordinates.jacobian (h : Coordinates I O X U F R c d) {g : G} (hg : g ∈ O)
    {x : E n} (hx : x ∈ X) :
    ContMDiffAt (I.prod 𝓘(ℝ,E n)) 𝓘(ℝ,ℝ) ∞
      (fun p : G × E n => absJacobian (F p.1) p.2) (g,x) := by
  have df := ContMDiffAt.mfderiv (fun (z : G × E n) t => F z.1 t) Prod.snd
    ((h.forward g hg x hx).comp ((g,x),x)
      ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd))
    (contMDiffAt_snd (n := ∞)) (by simp)
  have hd : ContDiff ℝ ∞ (fun A : E n →L[ℝ] E n => A.det) :=
    contDiffOn_univ.mp (Coordinate.det_smooth contDiffOn_id)
  have hn : (fderiv ℝ (F g) x).det ≠ 0 :=
    (h.chart hg (V := X) le_rfl).symm.inv_det_ne_zero hx
  apply (hd.contDiffAt.abs hn).contMDiffAt.comp (g,x)
    (f := fun p : G × E n => fderiv ℝ (F p.1) p.2)
  rw [← inTangentCoordinates_model_space (I := 𝓘(ℝ,E n)) (I' := 𝓘(ℝ,E n)) Prod.snd
    (fun z : G × E n => F z.1 z.2) (fun z : G × E n => fderiv ℝ (F z.1) z.2) (g,x)]
  simp only [mfderiv_eq_fderiv] at df
  exact df

lemma Coordinates.smoothRemainder {V W : Opens (E n)} (h : Coordinates I O X U F R c d)
    (hv : V ≤ X) {ρ : G → ℂ} (hr : ContMDiff I 𝓘(ℝ,ℂ) ∞ ρ)
    (hg : ∀ g ∈ tsupport ρ, g ∈ O ∧ MapsTo (F g) V W ∧ Patch V (F g))
    {k : Base n → ℂ} (hk : ContDiffOn ℝ ∞ k (kernelDomain W)) :
    Smooth I (kernelDomain V : Set _) (fun g => smoothInput (F g) (weight ρ c d g) k) := by
  intro g z hz
  by_cases ht : g ∈ tsupport ρ
  case neg =>
    apply (contMDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually ((isClosed_tsupport ρ).isOpen_compl.mem_nhds ht)]
      with w hw
    simp [smoothInput,inputFactor,weight,image_eq_zero_of_notMem_tsupport hw]
  obtain ⟨ho,hm,_⟩ := hg g ht
  let P := I.prod 𝓘(ℝ,Base n)
  let Y := fun w : G × Base n => (w.1,w.2.1)
  let Z := fun w : G × Base n => (w.1,w.2.2)
  have cy : ContMDiffAt P (I.prod 𝓘(ℝ,E n)) ∞ Y (g,z) :=
    contMDiffAt_fst.prodMk (contDiff_fst.contMDiff.contMDiffAt.comp _ contMDiffAt_snd)
  have cz : ContMDiffAt P (I.prod 𝓘(ℝ,E n)) ∞ Z (g,z) :=
    contMDiffAt_fst.prodMk (contDiff_snd.contMDiff.contMDiffAt.comp _ contMDiffAt_snd)
  have cf := ((h.forward g ho _ (hv hz.1)).comp (g,z) (f := Y) cy).prodMk_space
      ((h.forward g ho _ (hv hz.2)).comp (g,z) (f := Z) cz)
  have cj := (h.jacobian ho (hv hz.2)).comp (g,z) (f := Z) cz
  have ca := (h.output g ho _ (hv hz.1)).comp (g,z) (f := Y) cy
  have cb := (h.input g ho _ (hv hz.2)).comp (g,z) (f := Z) cz
  have ck := (hk.contDiffAt ((kernelDomain W).isOpen.mem_nhds
    (x := (F g z.1,F g z.2)) ⟨hm hz.1,hm hz.2⟩)).contMDiffAt.comp (g,z) cf
  let _ := smoothMul ℂ
  exact ((((hr.contMDiffAt.comp (g,z) contMDiffAt_fst).mul ca).mul cb).mul
    (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp _ cj)).mul ck

/-- Parameter estimate for the *fixed* left symbol in one patch. -/
def SymbolTransport : Prop :=
  ∀ {D H G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace H]
    (I : ModelWithCorners ℝ D H) [TopologicalSpace G] [ChartedSpace H G]
    [CompactSpace G] [Group G] [IsTopologicalGroup G] [LieGroup I ∞ G] [MeasurableSpace G] [OpensMeasurableSpace G]
    {n : ℕ} {X U V W : Opens (E n)} {O : Set G}
    {F R : G → E n → E n} {c d : G → E n → ℂ} {ρ : G → ℂ} {a : Sym n},
    Coordinates I O X U F R c d → IsOpen O → V ≤ X →
    ContMDiff I 𝓘(ℝ,ℂ) ∞ ρ → ClassicalSymbol W 0 a →
    ∀ P : Set G, IsOpen P → tsupport ρ ⊆ P → P ⊆ O →
    (∀ g ∈ P, MapsTo (F g) V W ∧ Patch V (F g)) →
    ∃ χ b, Expansion I V 0 (pulled F (weight ρ c d) a) χ b

theorem uniform_of_transport (transportSymbol : SymbolTransport) :
    Spec.uniformPullbackAverage := by
  intro D H G _ _ _ I _ _ _ _ _ _ _ _ _ μ _ _ n X U O g₀ x₀ F R c d J ho hg hx hj h
  obtain ⟨W,hw,a,⟨L,hl,_,A,ha,k,hk,he⟩,hc⟩ := hj.2 _ (h.maps _ hg hx)
  obtain ⟨P,V,hp,hgP,po,hxV,hv,patch⟩ := h.patch ho hg hx (Y := W) hw
  refine ⟨P,V,hp,hgP,po,hxV,hv,?_⟩
  intro Z hz ρ hr hs
  obtain ⟨K,hK⟩ := h.exists_pullback hv J ρ
  have hg' (g) (ht : g ∈ tsupport ρ) : g ∈ O ∧ MapsTo (F g) V W ∧ Patch V (F g) :=
    ⟨po (hs ht),patch _ (hs ht)⟩
  obtain ⟨χ,b,hex⟩ := transportSymbol I h ho hv hr (W := W) hc P hp hs po patch
  have hsm := h.smoothRemainder hv hr hg' hk
  obtain ⟨hcl,hi⟩ := assemble h hv hK hl ha he hg' hex hsm μ
  exact ⟨_,hK.restrict h hv hz,fun g => classical_restrict (hcl g) hz,hi.restrict hz⟩


lemma smoothResidual
    (hp : Smooth I (Coordinate.domain U) p) (hχ : SymbolCutoff χ)
    (hb : ∀ j, Smooth I ((U : Set _) ×ˢ (U : Set _) ×ˢ {ξ | ξ ≠ 0}) (b j)) (N : ℕ) :
    Smooth I (Coordinate.domain U) (residual p χ b N) := by
  intro g w hw
  refine (hp g w hw).sub ?_
  apply contMDiffAt_finsetSum
  intro j _
  by_cases hz : w.2.2 = 0
  · apply (contMDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    have ht : Tendsto (fun z : G × Coordinate.Arg n => z.2.2.2) (𝓝 (g,w)) (𝓝 0) := by
      rw [← hz]
      exact (show Continuous (fun z : G × Coordinate.Arg n => z.2.2.2) by fun_prop).continuousAt
    filter_upwards [ht.eventually hχ.2.1] with z h
    simp [h]
  let _ := smoothMul ℂ
  have cf : ContDiff ℝ ∞ (fun z : Coordinate.Arg n => χ z.2.2) :=
    hχ.1.comp (by fun_prop)
  exact (cf.contMDiff.contMDiffAt.comp _ contMDiffAt_snd).mul
    (hb j g w ⟨hw.1,hw.2.1,hz⟩)

/-- The fixed cutoff and its pullback agree at sufficiently large frequency, uniformly on each compact base rectangle. The transpose bounds the original frequency in terms of the transformed frequency. -/
lemma pulled_remainder {a : Sym n} {f : ℕ → Sym n} {ρ : G → ℂ}
    (hχ : SymbolCutoff χ)
    (hpatch : ∀ g ∈ tsupport ρ, Patch U (F g))
    (hc : ContinuousOn (fun z : G × Base n => Coordinate.meanDF (F z.1) z.2)
      (tsupport ρ ×ˢ (kernelDomain U : Set _)))
    (hp : Smooth I (Coordinate.domain U) (pulled F (weight ρ c d) a))
    (hb : ∀ j, Smooth I ((U : Set _) ×ˢ (U : Set _) ×ˢ {ξ | ξ ≠ 0})
      (pulled F (weight ρ c d) (f j))) (N : ℕ)
    (hq : Family I U (m-N) (pulled F (weight ρ c d) (remainderSym a χ f N))) :
    Family I U (m-N) (residual (pulled F (weight ρ c d) a) χ
      (fun j => pulled F (weight ρ c d) (f j)) N) := by
  apply Family.of_high hq (smoothResidual hp hχ hb N)
  intro K hs hk L ht hl
  obtain ⟨R,hR⟩ := hχ.2.2
  obtain ⟨A,hA⟩ := ((isClosed_tsupport ρ).isCompact.prod (hk.prod hl)).exists_bound_of_continuousOn
    ((Coordinate.transposeR n).continuous.comp_continuousOn
      (hc.mono (prod_mono (Subset.refl _) (prod_mono hs ht))))
  refine ⟨max R (|A| * |R|),fun g x hx y hy ξ hξ => ?_⟩
  by_cases hg : g ∈ tsupport ρ
  case neg =>
    filter_upwards with w
    simp [residual,pulled,transport,symbolInput,inputFactor,weight,image_eq_zero_of_notMem_tsupport hg]
  let w := (x,y,ξ)
  have hm : w ∈ Coordinate.domain U := ⟨hs hx,ht hy,trivial⟩
  have hη : R < ‖(Coordinate.coord (F g) w).2‖ := by
    by_contra! hh
    have bd := (Coordinate.transposeR n (Coordinate.meanDF (F g) (x,y))).le_opNorm
      ((Coordinate.coord (F g) w).2)
    have eq : Coordinate.transposeR n (Coordinate.meanDF (F g) (x,y))
        ((Coordinate.coord (F g) w).2) = ξ :=
      Coordinate.transpose_dualInv ((hpatch g hg).2.2 (x,y) ⟨hs hx,ht hy⟩) ξ
    rw [eq] at bd
    exact (not_le.mpr (max_lt_iff.mp hξ).2) (bd.trans (mul_le_mul
      ((hA (g,x,y) ⟨hg,hx,hy⟩).trans (le_abs_self _)) (hh.trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)))
  have h₁ : R < ‖w.2.2‖ := (max_lt_iff.mp hξ).1
  have h₂ := (Coordinate.coord_smooth (hpatch g hg)).continuousOn.continuousAt
    ((Coordinate.domain_open U).mem_nhds hm)
  have hz : ContinuousAt (fun v : Coordinate.Arg n => ‖v.2.2‖) w := by fun_prop
  filter_upwards [hz.eventually (lt_mem_nhds h₁),h₂.snd.norm.eventually (lt_mem_nhds hη)]
    with v hv hv'
  have hy' : χ (Coordinate.dualInv (Coordinate.meanDF (F g) (v.1,v.2.1)) v.2.2) = 1 := hR _ hv'
  simp [residual,pulled,transport,symbolInput,remainderSym,hR _ hv,hy',mul_sub,Finset.mul_sum,
    sub_div,Finset.sum_div]
section Pullback
open Coordinate hiding Base Family Expansion
variable {S : Set G} {ρ : G → ℂ}

lemma Regular.inverseMean (hm : Regular I S (kernelDomain U : Set _) (fun g => meanDF (F g)))
    (hp : ∀ g ∈ S, Patch U (F g)) :
    Regular I S (kernelDomain U : Set _) (fun g z => dualInv (meanDF (F g) z)) := by
  intro g hg z hz
  obtain ⟨e,he⟩ := adjoint_equiv _ ((hp g hg).2.2 z hz)
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (transposeR n (meanDF (F g) z)) := by
    change ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (ContinuousLinearMap.adjoint (meanDF (F g) z))
    rw [← he]
    exact contDiffAt_map_inverse _
  exact hi.contMDiffAt.comp (g,z)
    (f := fun w : G × Base n => transposeR n (meanDF (F w.1) w.2))
    ((transposeR n).contDiff.contMDiff.contMDiffAt.comp (g,z)
      (f := fun w : G × Base n => meanDF (F w.1) w.2) (hm g hg z hz))

def amplitudeFactor (F : G → E n → E n) (u : G → Base n → ℂ) (g : G) (z : Base n) :=
  inputFactor (F g) (u g) z / (|(meanDF (F g) z).det| : ℝ)

lemma factor_regular {u : G → Base n → ℂ} (h : Data I S U F)
    (hu : Smooth I (kernelDomain U : Set _) (fun g => inputFactor (F g) (u g))) :
    Regular I S (kernelDomain U : Set _) (amplitudeFactor F u) := by
  intro g hg z hz
  have hd : ContDiff ℝ ∞ (fun A : EndR n => A.det) :=
    contDiffOn_univ.mp (det_smooth contDiffOn_id)
  have hn := (h.patches g hg).2.2 z hz
  have hi : ContDiffAt ℝ ∞ (fun A : EndR n => ((|A.det| : ℝ) : ℂ)⁻¹) (meanDF (F g) z) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hd.contDiffAt.abs hn)).inv (by
      simpa using hn)
  let _ := smoothMul ℂ
  simp only [amplitudeFactor,div_eq_mul_inv]
  exact (hu g z hz).mul (hi.contMDiffAt.comp (g,z)
    (f := fun w : G × Base n => meanDF (F w.1) w.2) (h.mean g hg z hz))

lemma pulled_eq (u : G → Base n → ℂ) (a : Sym n) (g : G) (w : Arg n) :
    pulled F u a g w = amplitudeFactor F u g (base w) * a (coord (F g) w) := by
  simp only [pulled,transport,symbolInput,amplitudeFactor,base,coord]
  ring

lemma regularPull {Y : Opens (E n)} {a : Sym n} {T : Set (E n)}
    (h : Data I (tsupport ρ) U F)
    (hm : ∀ g ∈ tsupport ρ, MapsTo (F g) U Y)
    (hu : Regular I (tsupport ρ) (kernelDomain U : Set _) (amplitudeFactor F (weight ρ c d)))
    (ht : IsOpen T) (ha : ContDiffOn ℝ ∞ a ((Y : Set _) ×ˢ T))
    (ht' : ∀ g ∈ tsupport ρ, ∀ w ∈ (U : Set _) ×ˢ (U : Set _) ×ˢ T, (coord (F g) w).2 ∈ T) :
    Smooth I ((U : Set _) ×ˢ (U : Set _) ×ˢ T) (pulled F (weight ρ c d) a) := by
  intro g w hw
  by_cases hg : g ∈ tsupport ρ
  case neg =>
    apply (contMDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually ((isClosed_tsupport ρ).isOpen_compl.mem_nhds hg)]
      with z hz
    simp [pulled,transport,symbolInput,inputFactor,weight,image_eq_zero_of_notMem_tsupport hz]
  let P := I.prod 𝓘(ℝ,Arg n)
  let B := fun z : G × Arg n => (z.1,base z.2)
  have hb : ContMDiffAt P (I.prod 𝓘(ℝ,Base n)) ∞ B (g,w) :=
    contMDiffAt_fst.prodMk ((baseL n).contDiff.contMDiff.contMDiffAt.comp _ contMDiffAt_snd)
  have bw : base w ∈ kernelDomain U := ⟨hw.1,hw.2.1⟩
  have hc : ContMDiffAt P 𝓘(ℝ,Base n) ∞
      (fun z : G × Arg n => coord (F z.1) z.2) (g,w) :=
    ((h.forward g hg _ hw.1).comp (g,w) (f := fun z => (z.1,z.2.1))
      (contMDiffAt_fst.prodMk (contDiff_fst.contMDiff.contMDiffAt.comp _ contMDiffAt_snd))).prodMk_space
      (((h.inv g hg _ bw).comp (g,w) (f := B) hb).clm_apply
        ((freqL n).contDiff.contMDiff.contMDiffAt.comp _ contMDiffAt_snd))
  have hy : coord (F g) w ∈ (Y : Set _) ×ˢ T := ⟨hm g hg hw.1,ht' g hg w hw⟩
  let _ := smoothMul ℂ
  simp only [pulled_eq]
  exact ((hu g hg _ bw).comp (g,w) (f := B) hb).mul
    ((ha.contDiffAt ((Y.isOpen.prod ht).mem_nhds hy)).contMDiffAt.comp (g,w) hc)

lemma pulledFamily {Y : Opens (E n)} {a : Sym n}
    (h : Data I (tsupport ρ) U F)
    (hm : ∀ g ∈ tsupport ρ, MapsTo (F g) U Y)
    (hu : Regular I (tsupport ρ) (kernelDomain U : Set _) (amplitudeFactor F (weight ρ c d)))
    (ha : IsSymbol Y m a) : Family I U m (pulled F (weight ρ c d) a) := by
  have ho := (UniformOrder.smooth hu).mul (UniformOrder.pull hm ha)
  rw [zero_add] at ho
  refine UniformOrder.family (ho.congr ?_) h (regularPull h hm hu isOpen_univ ha.2.1
    (fun _ _ _ _ => trivial)) ?_
  · intro g hg w _
    exact (pulled_eq _ _ g w).symm
  intro g hg
  funext w
  simp [pulled,transport,symbolInput,inputFactor,weight,image_eq_zero_of_notMem_tsupport hg]
end Pullback

theorem symbolTransport : SymbolTransport := by
  intro D H G _ _ _ I _ _ _ _ _ _ _ _ n X U V W O F R c d ρ a h ho hv hr ha P hp hs po patch
  obtain ⟨χ,f,ha,hχ,hf,hrest⟩ := ha
  have hF : Regular I P (V : Set _) F :=
    fun g hg x hx => h.forward g (po hg) x (hv hx)
  have hmean := mean_regular hp hF (fun g hg => (patch g hg).2)
  have H : Data I (tsupport ρ) V F :=
    ⟨(isClosed_tsupport ρ).isCompact,fun g hg => (patch g (hs hg)).2,
      fun g hg => hF g (hs hg),fun g hg => hmean g (hs hg),
      fun g hg => hmean.inverseMean (fun t ht => (patch t ht).2) g (hs hg)⟩
  have hm (g) (hg : g ∈ tsupport ρ) := (patch g (hs hg)).1
  have hi : Smooth I (kernelDomain V : Set _)
      (fun g => inputFactor (F g) (weight ρ c d g)) := by
    have h1 : ContDiffOn ℝ ∞ (fun _ : Base n => (1:ℂ)) (kernelDomain W) := contDiffOn_const
    simpa only [Smooth,smoothInput,mul_one] using h.smoothRemainder hv hr
      (fun g hg => ⟨po (hs hg),patch g (hs hg)⟩) h1
  have hu := factor_regular H hi
  have hpull := pulledFamily H hm hu ha
  have hb (j : ℕ) : Smooth I ((V : Set _) ×ˢ (V : Set _) ×ˢ {ξ | ξ ≠ 0})
      (pulled F (weight ρ c d) (f j)) := by
    refine regularPull H hm hu (isOpen_ne_fun continuous_id continuous_const) (hf j).2 ?_
    intro g hg w hw he
    have eq := Coordinate.transpose_dualInv
      ((H.patches g hg).2.2 (Coordinate.base w) ⟨hw.1,hw.2.1⟩) w.2.2
    change Coordinate.dualInv (Coordinate.meanDF (F g) (Coordinate.base w)) w.2.2 = 0 at he
    rw [he,map_zero] at eq
    exact hw.2.2 eq.symm
  refine ⟨χ,fun j => pulled F (weight ρ c d) (f j),hpull,hχ,hb,?_,?_⟩
  · intro j g x hx y hy ξ hn r hpos
    by_cases hg : g ∈ tsupport ρ
    · simp only [pulled_eq]
      exact Coordinate.pull_homogeneous (H.patches g hg) (hm g hg) (hf j).1
        (amplitudeFactor F (weight ρ c d) g) (z := (x,y)) ⟨hx,hy⟩ hn hpos
    simp [pulled,transport,symbolInput,inputFactor,weight,image_eq_zero_of_notMem_tsupport hg]
  intro N hn
  exact pulled_remainder hχ H.patches H.mean.cont hpull.smooth hb N
    (pulledFamily H hm hu (hrest N hn))

theorem uniformPullbackAverage : Spec.uniformPullbackAverage :=
  uniform_of_transport symbolTransport

end IndexGeometry.GEO12.Equivariant.LocalAverage
