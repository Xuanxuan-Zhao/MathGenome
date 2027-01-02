import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C01_01
import MathGenome.Internal.PointSetTopology.D10Topology.Ch10.CompleteGdeltaNecessary
import MathGenome.Internal.PointSetTopology.D10Topology.Ch10.CompleteGdeltaSufficient
import Mathlib.Order.Disjointed

namespace PC2D1.FND06.C01_01
open FND05.SequenceTrees TopologicalSpace Topology Set Filter
open D10Topology.Ch09 D10Topology.Ch10
universe u v

theorem polish_product (ι : Type u) [Countable ι] (X : ι → Type v) [∀ i, TopologicalSpace (X i)]
    [∀ i, PolishSpace (X i)] : PolishSpace (∀ i, X i) := by infer_instance

theorem polish_subspace_iff {X : Type u} [TopologicalSpace X] [PolishSpace X] (s : Set X) :
    PolishSpace s ↔ IsGδ s := by
  let := upgradeIsCompletelyMetrizable X
  constructor
  · intro h
    apply complete_subspace_is_gdelta (inferInstance : MetricSpace X) s
    exact (completelyMetrizable_iff_mathlib _).mpr (inferInstance : IsCompletelyMetrizableSpace s)
  · intro h
    have : IsCompletelyMetrizableSpace s := (completelyMetrizable_iff_mathlib _).mp
      (complete_gdelta_sufficient (inferInstance : MetricSpace X) s
        ((sequentiallyComplete_iff_mathlib _).mpr inferInstance) h)
    infer_instance

theorem baire_surjection (X : Type u) [TopologicalSpace X] [PolishSpace X] [Nonempty X] :
    ∃ f : Baire → X, Continuous f ∧ Function.Surjective f :=
  PolishSpace.exists_nat_nat_continuous_surjective X

/-- Record the first member of a small clopen cover containing the point. -/
private theorem smallCode (X : Type u) [MetricSpace X] [SecondCountableTopology X]
    [ZeroDimensionalSpace X] (ε : ℝ) (hε : 0 < ε) :
    ∃ f : X → ℕ, Continuous f ∧ ∀ x y, f x = f y → dist x y < ε := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨fun _ => 0, continuous_const, fun x => isEmptyElim x⟩
  | inr h =>
    choose U hU hxU hsub using fun x : X =>
      exists_isClopen_mem_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self (x := x) (half_pos hε))
    obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds
      (fun x => (hU x).isOpen.mem_nhds (hxU x))
    have cover (x : X) : ∃ y ∈ s, x ∈ U y := by
      simpa only [mem_iUnion, exists_prop] using
        (show x ∈ ⋃ y ∈ s, U y by rw [hcov]; trivial)
    obtain ⟨a, ha, _⟩ := cover h.some
    obtain ⟨e, he⟩ := hs.exists_surjective ⟨a, ha⟩
    let V (n : ℕ) := U (e n)
    have H (x : X) : ∃ n, x ∈ V n := by
      obtain ⟨y, hy, hxy⟩ := cover x
      obtain ⟨n, hn⟩ := he ⟨y, hy⟩
      exact ⟨n, by unfold V; rw [hn]; exact hxy⟩
    let f := fun x => Nat.find (H x)
    refine ⟨f, continuous_iff_continuousAt.mpr fun x => ?_, ?_⟩
    · have op (n : ℕ) : IsOpen (f ⁻¹' {n}) := by
        unfold f
        rw [preimage_find_eq_disjointed V H, disjointed_eq_inter_compl]
        exact (hU (e n)).isOpen.inter ((Set.finite_Iio n).isOpen_biInter
          (f := fun j => (V j)ᶜ) fun j _ => (hU (e j)).isClosed.isOpen_compl)
      exact tendsto_nhds_of_eventually_eq ((op (f x)).mem_nhds (show x ∈ f ⁻¹' {f x} from rfl))
    · intro x y hxy
      have hx : x ∈ V (f x) := Nat.find_spec (H x)
      rw [hxy] at hx
      have hy : y ∈ V (f y) := Nat.find_spec (H y)
      exact (dist_triangle_right x y (e (f y))).trans_lt
        ((add_lt_add (Metric.mem_ball.mp (hsub _ hx)) (Metric.mem_ball.mp (hsub _ hy))).trans_eq
          (add_halves ε))

private theorem eventually_digit {α : Type u} {l : Filter α} {f : α → Baire} {b : Baire}
    (h : Tendsto f l (𝓝 b)) (n : ℕ) : ∀ᶠ i in l, f i n = b n :=
  (tendsto_pi_nhds.mp h n) ((isOpen_discrete {b n}).mem_nhds (mem_singleton _))

theorem closed_baire_model (X : Type u) [TopologicalSpace X] [PolishSpace X]
    [ZeroDimensionalSpace X] : ∃ s : Set Baire, IsClosed s ∧ Nonempty (X ≃ₜ s) := by
  let := upgradeIsCompletelyMetrizable X
  choose g hg hsmall using fun n : ℕ =>
    smallCode X (1 / ((n : ℝ) + 1)) (by positivity)
  let f : X → Baire := fun x n => g n x
  have hf : Continuous f := continuous_pi hg
  have control (ε : ℝ) (hε : 0 < ε) : ∃ n, ∀ x y, f x n = f y n → dist x y < ε := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨n, fun x y he => (hsmall n x y he).trans hn⟩
  have inj : Function.Injective f := by
    intro x y he
    by_contra hne
    obtain ⟨n, hn⟩ := control _ (dist_pos.mpr hne)
    exact lt_irrefl _ (hn x y (congrFun he n))
  have emb : IsEmbedding f := by
    refine IsEmbedding.mk' f inj fun x =>
      le_antisymm ?_ (tendsto_iff_comap.mp (hf.tendsto x))
    change Tendsto (fun z : X => z) (comap f (𝓝 (f x))) (𝓝 x)
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := control ε hε
    exact (eventually_digit (f := f) tendsto_comap n).mono fun z hz => hn z x hz
  refine ⟨range f, IsSeqClosed.isClosed ?_, ⟨emb.toHomeomorph⟩⟩
  intro u b hu hb
  choose v hv using hu
  have hlim : Tendsto (f ∘ v) atTop (𝓝 b) := by
    rwa [show f ∘ v = u from funext hv]
  have hc : CauchySeq v := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := control ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_digit hlim n)
    exact ⟨N, fun i hi j hj => hn _ _ ((hN i hi).trans (hN j hj).symm)⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨x, tendsto_nhds_unique ((hf.tendsto x).comp hx) hlim⟩

end PC2D1.FND06.C01_01
