import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SurfaceMontel
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C04_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C01_06
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.UniformSpace.UniformApproximation

open Set Filter D12Complex D12Complex.Surfaces
open scoped Topology
namespace FourVolumeAnalysis.AN04

/-- Refine successively on the open sets, keeping the diagonal inside every
earlier subsequence with indices tending to infinity. -/
private theorem diagonal {X : Type*} [TopologicalSpace X] (F : ℕ → X → ℂ) (U : ℕ → Set X)
    (step : ∀ i (a : ℕ → ℕ), ∃ (b : ℕ → ℕ) (g : X → ℂ), StrictMono b ∧
      TendstoLocallyUniformlyOn (fun n => F (a (b n))) g atTop (U i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ g : X → ℂ,
      TendstoLocallyUniformlyOn (fun n => F (φ n)) g atTop (U i) := by
  choose b g hb hg using step
  let a : ℕ → ℕ → ℕ := Nat.rec id (fun i r => r ∘ b i r)
  have ha (i : ℕ) : StrictMono (a i) := by
    induction i with
    | zero => exact strictMono_id
    | succ i ih => exact ih.comp (hb i (a i))
  let φ : ℕ → ℕ := fun n => a n n
  have hm : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact ha n ((Nat.lt_succ_self n).trans_le ((hb n (a n)).id_le _))
  have tail (i n : ℕ) (h : i ≤ n) (m : ℕ) : ∃ k ≥ m, a n m = a i k := by
    induction n, h using Nat.le_induction generalizing m with
    | base => exact ⟨m, le_rfl, rfl⟩
    | succ n _ ih =>
      obtain ⟨k, hk, he⟩ := ih (b n (a n) m)
      exact ⟨k, ((hb n (a n)).id_le m).trans hk, he⟩
  refine ⟨φ, hm, fun i => ⟨g i (a i), ?_⟩⟩
  intro u hu x hx
  obtain ⟨t, ht, ht'⟩ := hg i (a i) u hu x hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht'
  refine ⟨t, ht, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (i+1)] with n hn hi
  obtain ⟨k, hk, he⟩ := tail (i+1) n hi n
  change φ n = a i (b i (a i) k) at he
  rw [he]
  exact hN k (hn.trans hk)

private theorem chartSubsequence {X : Type*} [TopologicalSpace X] (S : RiemannSurface X)
    (F : ℕ → X → ℂ) (hF : ∀ j, ScalarHolomorphic S (F j))
    (hb : ∀ j x, ‖F j x‖ < 1) (e : ComplexChart X) (he : e ∈ S.atlas) :
    ∃ (b : ℕ → ℕ) (g : X → ℂ), StrictMono b ∧
      TendstoLocallyUniformlyOn (fun n => F (b n)) g atTop e.val.source := by
  let G : ℕ → ℂ → ℂ := fun n => F n ∘ e.val.symm
  have hol : ∀ g ∈ range G, HolomorphicOn e.val.target g := by
    rintro _ ⟨j, rfl⟩
    exact (hF j).2 e he
  have normal := (C04_01.montel _ _ e.val.open_target hol).mp
  have h := normal (by
    intro K _ _
    refine ⟨1, zero_le_one, ?_⟩
    rintro _ ⟨j, rfl⟩ z _
    exact (hb j _).le) G (fun n => mem_range_self n)
  obtain ⟨b, g, hm, _, hl⟩ := h
  refine ⟨b, g ∘ e.val, hm, (hl.comp e.val e.val.mapsTo e.val.continuousOn).congr ?_⟩
  intro n x hx
  simp only [G, Function.comp_apply, e.val.left_inv hx]

theorem surfaceMontel : Specs.FourVolumeAnalysis.AN04.surfaceMontel_type := by
  intro X inst S F hF hb
  let := S.connected
  let := S.secondCountable
  choose c hc hxc using S.isAtlas.1
  obtain ⟨p, hp⟩ := isLindelof_univ.indexed_countable_subcover
    (fun x => (c x).val.source) (fun x => (c x).val.open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, hxc x⟩)
  let U := fun i => (c (p i)).val.source
  have cover (x : X) : ∃ i, x ∈ U i := mem_iUnion.mp (hp (mem_univ x))
  obtain ⟨φ, hm, h⟩ := diagonal F U fun i a =>
    chartSubsequence S (F ∘ a) (fun j => hF (a j)) (fun j => hb (a j)) _ (hc (p i))
  choose g hg using h
  have point (x : X) : ∃ z, Tendsto (fun j => F (φ j) x) atTop (𝓝 z) := by
    obtain ⟨i, hi⟩ := cover x
    exact ⟨_, (hg i).tendsto_at hi⟩
  choose f hf using point
  have hl : TendstoLocallyUniformly (fun j => F (φ j)) f atTop := by
    intro u hu x
    obtain ⟨i, hi⟩ := cover x
    have eq : EqOn (g i) f (U i) :=
      fun y hy => tendsto_nhds_unique ((hg i).tendsto_at hy) (hf y)
    have hloc := (hg i).congr_right eq u hu x hi
    rw [nhdsWithin_eq_nhds.mpr (show U i ∈ 𝓝 x from (c (p i)).val.open_source.mem_nhds hi)] at hloc
    exact hloc
  have charts (e : ComplexChart X) (he : e ∈ maximalAtlas S.atlas) :=
    C01_06.holomorphicLimit e.val.target (fun j => F (φ j) ∘ e.val.symm)
      (f ∘ e.val.symm) e.val.open_target
      (fun j => scalarHolomorphic_chart_independent S _ (hF (φ j)) e he)
      (hl.tendstoLocallyUniformlyOn.comp e.val.symm (mapsTo_univ _ _) e.val.symm.continuousOn)
  exact ⟨φ, f, hm, ⟨hl.continuous (.of_forall fun j => (hF (φ j)).1),
    fun e he => (charts e (subset_maximalAtlas S.isAtlas he)).1⟩,
    fun x => le_of_tendsto (hf x).norm (.of_forall fun j => (hb (φ j) x).le),
    hl, fun e he => (charts e he).2⟩

end FourVolumeAnalysis.AN04
