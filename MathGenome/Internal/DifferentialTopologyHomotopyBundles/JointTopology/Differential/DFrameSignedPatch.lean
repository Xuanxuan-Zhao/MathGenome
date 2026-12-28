import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DFrameSignedPatch
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
namespace JointTopology.DFrameSignedPatch
open FrameBoundary SmoothManifolds ModelData DoubleData DiskCollar PairData Set Filter Topology
open scoped ContDiff

private theorem cutOffGerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Plane} {s : Set Plane} (hs : s ∈ 𝓝 x) (A : Plane → E)
    (ha : ∀ᶠ p in 𝓝 x, ContDiffAt ℝ ∞ A p) :
    ∃ B : Plane → E, ContDiff ℝ ∞ B ∧ B =ᶠ[𝓝 x] A ∧ ∀ p ∉ s, B p = 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hs ha)
  let c : ContDiffBump x :=
    ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let b : Plane → ℝ := c
  have hb : ContDiff ℝ ∞ b := c.contDiff
  have hz (p : Plane) (hp : p ∉ Metric.closedBall x r) : b p = 0 :=
    c.zero_of_le_dist (le_of_not_ge hp)
  refine ⟨fun p => b p • A p, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ Metric.closedBall x r
    · have h : ContDiffAt ℝ ∞ A p := (hsub hp).2
      exact hb.contDiffAt.smul h
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hp] with q hq
      exact (congrArg (· • A q) (hz q hq)).trans (zero_smul ℝ _)
  · have he : b =ᶠ[𝓝 x] (fun _ => 1) :=
      c.eventuallyEq_one
    filter_upwards [he] with p hp
    exact (congrArg (· • A p) hp).trans (one_smul ℝ _)
  · intro p hp
    change b p • A p = 0
    rw [hz p (fun h => hp (hsub h).1), zero_smul]

variable {d : ℕ}

private theorem signed (A : Plane → Columns d) (e : ℝ → Fin d → ℝ)
    (ha : ∀ r : ℝ, r = 0 ∨ r = 1 → ∀ᶠ p in 𝓝 (alpha r), ContDiffAt ℝ ∞ A p) :
    ∃ B : Plane → Columns d, ContDiff ℝ ∞ B ∧
      ∀ r : ℝ, r = 0 ∨ r = 1 → ∀ᶠ p in 𝓝 (alpha r), B p = fun i => e r i • A p i := by
  let C (r : ℝ) (p : Plane) : Columns d := fun i => e r i • A p i
  have hc (r : ℝ) (hr : r = 0 ∨ r = 1) :
      ∀ᶠ p in 𝓝 (alpha r), ContDiffAt ℝ ∞ (C r) p := by
    filter_upwards [ha r hr] with p hp
    exact contDiffAt_pi.mpr fun i => (contDiffAt_const (c := e r i)).smul (contDiffAt_pi.mp hp i)
  obtain ⟨s,t,hs,ht,hx,hy,hd⟩ := t2_separation (show alpha 0 ≠ alpha 1 by simp [alpha])
  obtain ⟨B,hB,hBe,hBz⟩ := cutOffGerm (hs.mem_nhds hx) _ (hc 0 (.inl rfl))
  obtain ⟨D,hD,hDe,hDz⟩ := cutOffGerm (ht.mem_nhds hy) _ (hc 1 (.inr rfl))
  refine ⟨fun p => B p + D p, hB.add hD, ?_⟩
  rintro r (rfl|rfl)
  · filter_upwards [hBe, hs.mem_nhds hx] with p hp h
    rw [hDz p (disjoint_left.mp hd h), add_zero]
    exact hp
  · filter_upwards [hDe, ht.mem_nhds hy] with p hp h
    rw [hBz p (disjoint_right.mp hd h), zero_add]
    exact hp

private theorem mul_sign {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp

private theorem toCorner (r : ℝ) (hr : r = 0 ∨ r = 1) :
    Tendsto (planar r) (𝓝 (r,r)) (𝓝 (alpha r)) := by
  have h : Continuous (planar r) := by
    unfold planar alpha beta height
    fun_prop
  have he : planar r (r,r) = alpha r := by
    rcases hr with rfl|rfl <;> simp [planar, beta, alpha, height]
    rfl
  exact he ▸ (show Tendsto (planar r) (𝓝 (r,r)) (𝓝 (planar r (r,r))) from h.continuousAt)

theorem patch : patchType := by
  intro d a M inst S L T hS hd hL hT f hf g h U ψ hcol G H hg ε δ hs
  obtain ⟨A, hA, ha⟩ := signed G ε fun r hr => (hg r hr).2.mono fun _ hp => hp.1
  obtain ⟨B, hB, hb⟩ := signed H δ fun r hr => (hg r hr).2.mono fun _ hp => hp.2
  refine ⟨A, B, hA, hB, ?_⟩
  intro r hr
  have he := (ha r hr).and (hb r hr)
  refine ⟨?_, he⟩
  obtain ⟨X,Y,hx,hy,harc,hF,hbij,e,k,hes,hks,hform⟩ := (hg r hr).1
  refine ⟨X,Y,hx,hy,harc,hF,hbij,fun i => ε r i * e i,fun i => δ r i * k i,
    fun i => mul_sign ((hs r hr).1 i) (hes i),
    fun i => mul_sign ((hs r hr).2 i) (hks i), ?_⟩
  filter_upwards [hform, (toCorner r hr).eventually he] with p hp hAB
  refine ⟨hp.1, fun i => ?_⟩
  rw [hAB.1, hAB.2]
  constructor <;> simp only [(hp.2 i).1, (hp.2 i).2, mul_smul]

end JointTopology.DFrameSignedPatch
