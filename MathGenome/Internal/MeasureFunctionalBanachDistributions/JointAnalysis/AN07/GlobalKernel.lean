import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.GlobalKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.LocalKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.KernelUniqueness
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestStages

noncomputable section
open TopologicalSpace P102.U4
namespace JointAnalysis.AN07
namespace GlobalKernel

variable {d : ℕ} {U : Opens (Space d)}

private lemma extend_eval {W : Opens (Space d)} (i : W ≤ U) (f : TestSpace ℂ W) (x : Space d) :
    zeroExtension ℂ i f x = f x := by
  simp [zeroExtension, P102.U4.zeroExtension, i]

private lemma extend_twice {W Z : Opens (Space d)} (i : W ≤ Z) (j : Z ≤ U)
    (f : TestSpace ℂ W) :
    zeroExtension ℂ j (zeroExtension ℂ i f) = zeroExtension ℂ (i.trans j) f := by
  apply TestFunction.ext
  intro x
  simp only [extend_eval]

/-- Compatible distributions on increasing opens determine a continuous functional
by evaluating each test in any member containing its support. -/
private lemma glue (R : ℕ → Opens (Space d)) (mono : Monotone R)
    (cover : ∀ x ∈ U, ∃ n, x ∈ R n)
    (K : ∀ n, DistributionSpace ℂ (R n))
    (agree : ∀ i j (h : i ≤ j), restrictDistribution (mono h) (K j) = K i) :
    ∃ T : DistributionSpace ℂ U, ∀ (f : TestSpace ℂ U) (n : ℕ) (g : TestSpace ℂ (R n)),
      (∀ x, f x = g x) → T f = K n g := by
  have cofinal (C : Compacts (Space d)) (hc : (C : Set (Space d)) ⊆ U) :
      ∃ n, (C : Set (Space d)) ⊆ R n :=
    C.isCompact.elim_directed_cover (fun n => (R n : Set (Space d))) (fun n => (R n).isOpen)
      (fun x hx => Set.mem_iUnion.mpr (cover x (hc hx)))
      (fun i j => ⟨max i j, mono (le_max_left i j), mono (le_max_right i j)⟩)
  choose idx sub using cofinal
  have rep (f : TestSpace ℂ U) : ∃ n, ∃ g : TestSpace ℂ (R n), ∀ x, f x = g x := by
    let C : Compacts (Space d) := ⟨tsupport f, f.hasCompactSupport⟩
    exact ⟨idx C f.tsupport_subset,
      ⟨f, f.contDiff, f.hasCompactSupport, sub C f.tsupport_subset⟩, fun _ => rfl⟩
  choose m localTest eqn using rep
  let F (f : TestSpace ℂ U) := K (m f) (localTest f)
  have eval (f : TestSpace ℂ U) (n : ℕ) (g : TestSpace ℂ (R n))
      (he : ∀ x, f x = g x) : F f = K n g := by
    let k := max (m f) n
    have i : m f ≤ k := le_max_left _ _
    have j : n ≤ k := le_max_right _ _
    unfold F
    rw [← agree _ k i, ← agree _ k j]
    change K k (zeroExtension ℂ (mono i) (localTest f)) = K k (zeroExtension ℂ (mono j) g)
    congr 1
    apply TestFunction.ext
    intro x
    rw [extend_eval, extend_eval, ← eqn, he]
  refine ⟨TestFunction.limitCLM ℂ F
    (fun C hc => (K (idx C hc)).comp (stageInclusion ℂ (sub C hc))) ?_, eval⟩
  intro C hc f
  exact eval _ _ (stageInclusion ℂ (sub C hc) f) (fun _ => rfl)

private def part (e : TestExhaustion U) (n : ℕ) : Opens (Space d) :=
  ⟨interior (e.compact n : Set (Space d)), isOpen_interior⟩

private lemma inc (e : TestExhaustion U) (n : ℕ) : part e n ≤ U :=
  interior_subset.trans (e.subset_open n)

private lemma increasing (e : TestExhaustion U) : Monotone (part e) :=
  fun _ _ h => interior_mono (e.monotone h)

private lemma close_le (e : TestExhaustion U) (n : ℕ) :
    closure (part e n : Set (Space d)) ⊆ (e.compact n : Set (Space d)) :=
  closure_minimal interior_subset (e.compact n).isCompact.isClosed

private lemma contains (e : TestExhaustion U) (C : Set (Space d)) (hc : IsCompact C)
    (hu : C ⊆ U) : ∃ n, C ⊆ (part e n : Set (Space d)) := by
  obtain ⟨n, hn⟩ := TestStages.exhaustions.2 d U e ⟨C, hc⟩ hu
  exact ⟨n+1, Set.Subset.trans hn (e.subset_interior_succ n)⟩

private lemma compactPart (e : TestExhaustion U) (n : ℕ) :
    IsCompact (closure (part e n : Set (Space d))) :=
  (e.compact n).isCompact.of_isClosed_subset isClosed_closure (close_le e n)

private lemma inPart (e : TestExhaustion U) (x : Space d) (hx : x ∈ U) :
    ∃ n, x ∈ part e n := by
  change x ∈ (U : Set (Space d)) at hx
  rw [← e.interiors_cover] at hx
  exact Set.mem_iUnion.mp hx

private lemma localize (e : TestExhaustion U) (f : TestSpace ℂ U) :
    ∃ n, ∀ k, n ≤ k → ∃ g : TestSpace ℂ (part e k), zeroExtension ℂ (inc e k) g = f := by
  obtain ⟨n, hn⟩ := contains e _ f.hasCompactSupport f.tsupport_subset
  refine ⟨n, fun k h => ⟨⟨f, f.contDiff, f.hasCompactSupport,
    fun _ hx => increasing e h (hn hx)⟩, ?_⟩⟩
  apply TestFunction.ext
  intro x
  rw [extend_eval]
  rfl

end GlobalKernel

open GlobalKernel

theorem globalKernel : Expected.GlobalKernel := by
  intro a b ha hb U V B h₁ h₂
  obtain ⟨e⟩ := TestStages.exhaustions.1 a U
  obtain ⟨p⟩ := TestStages.exhaustions.1 b V
  let R (n : ℕ) := productOpen (part e n) (part p n)
  have mono : Monotone R := fun _ _ h _ hz =>
    ⟨increasing e h hz.1, increasing p h hz.2⟩
  have cover : ∀ z ∈ productOpen U V, ∃ n, z ∈ R n := by
    intro z hz
    obtain ⟨i, hi⟩ := inPart e _ hz.1
    obtain ⟨j, hj⟩ := inPart p _ hz.2
    exact ⟨max i j, increasing e (le_max_left i j) hi, increasing p (le_max_right i j) hj⟩
  choose K hK using fun n => localKernel a b ha hb U V B h₁ h₂
    (part e n) (part p n) (inc e n) (inc p n)
    (compactPart e n) ((close_le e n).trans (e.subset_open n))
    (compactPart p n) ((close_le p n).trans (p.subset_open n))
  have agree : ∀ i j (h : i ≤ j), restrictDistribution (mono h) (K j) = K i := by
    intro i j h
    apply kernelRestriction a b _ _ _ _ (increasing e h) (increasing p h)
    intro f g H t hH ht
    rw [← hK j _ _ H hH, ← hK i f g t ht, extend_twice, extend_twice]
  obtain ⟨T, hT⟩ := glue R mono cover K agree
  refine ⟨T, ?_⟩
  intro f g t ht
  obtain ⟨i, hi⟩ := localize e f
  obtain ⟨j, hj⟩ := localize p g
  obtain ⟨u, rfl⟩ := hi (max i j) (le_max_left _ _)
  obtain ⟨v, rfl⟩ := hj (max i j) (le_max_right _ _)
  rw [hT t (max i j) (productTest u v) ?_]
  · exact hK _ u v _ (fun _ => rfl)
  · intro z
    rw [ht, extend_eval, extend_eval]
    rfl

end JointAnalysis.AN07
