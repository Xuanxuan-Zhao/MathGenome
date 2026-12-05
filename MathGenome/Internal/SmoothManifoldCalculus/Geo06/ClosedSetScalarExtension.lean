import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ClosedSetScalarExtension
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothPartitions
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace Geo06.ClosedSetScalarExtension

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.PartitionData
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothPartitions
open Specs.Geo06.ClosedSetScalarExtension
open Set Filter
open scoped Topology BigOperators

universe u

variable {n k : ℕ} {M : Type u} [TopologicalSpace M]
  {B : Set (MixedModelChartValue n M)}

private theorem mixedSmooth_zero (x : M) :
    MixedSmoothToEuclideanAt B (fun _ => (0 : Euclidean k)) x :=
  ⟨continuousAt_const, fun _ _ _ =>
    ⟨univ, isOpen_univ, mem_univ _, fun _ => 0, contDiffOn_const, .rfl⟩⟩

private theorem MixedSmoothToEuclideanAt.congr_germ {g h : M → Euclidean k} {x : M}
    (hg : MixedSmoothToEuclideanAt B g x) (heq : g =ᶠ[𝓝 x] h) :
    MixedSmoothToEuclideanAt B h x := by
  refine ⟨hg.1.congr heq, ?_⟩
  intro e he hx
  obtain ⟨V, hV, hxV, G, hG, hGg⟩ := hg.2 e he hx
  exact ⟨V, hV, hxV, G, hG, hGg.trans heq⟩

private theorem weight_eq_zero {w : M → ℝ} {x : M} (hx : x ∉ sectionSupport w) :
    w x = 0 := by
  by_contra hw
  exact hx (subset_closure hw)

private theorem mixedSmooth_weighted {w : M → ℝ} {g : M → Euclidean k} {V : Set M}
    (hw : MixedScalarSmoothValue B w)
    (hg : ∀ x ∈ V, MixedSmoothToEuclideanAt B g x)
    (hs : sectionSupport w ⊆ V) (x : M) :
    MixedSmoothToEuclideanAt B (fun y => w y • g y) x := by
  by_cases hx : x ∈ sectionSupport w
  · obtain ⟨hc, hchart⟩ := hg x (hs hx)
    refine ⟨(hw x).1.smul hc, ?_⟩
    intro e he hxe
    obtain ⟨W, hW, hxW, Q, hQ, hQw⟩ := (hw x).2 e he hxe
    obtain ⟨T, hT, hxT, G, hG, hGg⟩ := hchart e he hxe
    have hQ₀ := (contDiffOn_pi.mp hQ) (0 : Fin 1)
    refine ⟨W ∩ T, hW.inter hT, ⟨hxW, hxT⟩, fun z => Q z 0 • G z,
      (hQ₀.mono inter_subset_left).smul (hG.mono inter_subset_right), ?_⟩
    filter_upwards [hQw, hGg] with y hyw hyg
    rw [congrFun hyw (0 : Fin 1), hyg]
  · apply MixedSmoothToEuclideanAt.congr_germ (mixedSmooth_zero x)
    filter_upwards [isClosed_closure.compl_mem_nhds hx] with y hy
    rw [weight_eq_zero hy, zero_smul]

private theorem mixedSmooth_finsum {ι : Type u} {g : ι → M → Euclidean k}
    (hg : ∀ i x, MixedSmoothToEuclideanAt B (g i) x)
    (hf : LocallyFinite (fun i => sectionSupport (g i))) (x : M) :
    MixedSmoothToEuclideanAt B (fun y => ∑ᶠ i, g i y) x := by
  have hf' : LocallyFinite (fun i => Function.support (g i)) :=
    hf.subset (fun _ => subset_closure)
  obtain ⟨I, hlocal⟩ := finsum_eventually_eq_sum hf' x
  have heq : (fun y => ∑ᶠ i, g i y) =ᶠ[𝓝 x] (fun y => ∑ i ∈ I, g i y) := hlocal
  apply MixedSmoothToEuclideanAt.congr_germ _ heq.symm
  refine ⟨tendsto_finsetSum I (fun i _ => (hg i x).1), ?_⟩
  intro e he hxe
  choose V hV hxV G hG hGg using (fun i => (hg i x).2 e he hxe)
  refine ⟨⋂ i ∈ I, V i, isOpen_biInter_finset (fun i _ => hV i),
    mem_iInter₂.mpr (fun i _ => hxV i), fun z => ∑ i ∈ I, G i z,
    ContDiffOn.sum (fun i hi => (hG i).mono (iInter₂_subset i hi)), ?_⟩
  exact (I.eventually_all.mpr (fun i _ => hGg i)).mono
    (fun _ heq => Finset.sum_congr rfl heq)

private theorem extend_with_partition (A U : Set M) (hA : IsClosed A) (hU : IsOpen U)
    (hAU : A ⊆ U) (f : A → Euclidean k)
    (hf : ∀ x : A, ∃ V : Set M, IsOpen V ∧ x.val ∈ V ∧
      ∃ g : M → Euclidean k, (∀ y ∈ V, MixedSmoothToEuclideanAt B g y) ∧
        ∀ y : A, y.val ∈ V → g y.val = f y)
    (partition : ∀ W : Option A → Set M,
      (∀ i, IsOpen (W i)) → (∀ x, ∃ i, x ∈ W i) →
      ∃ ρ : Option A → M → ℝ, (∀ i, MixedScalarSmoothValue B (ρ i)) ∧
        LocallyFinite (fun i => sectionSupport (ρ i)) ∧ (∀ x, ∑ᶠ i, ρ i x = 1) ∧
        IsSubordinate W ρ) :
    ∃ F : M → Euclidean k, (∀ x, MixedSmoothToEuclideanAt B F x) ∧
      (∀ x : A, F x.val = f x) ∧ sectionSupport F ⊆ U := by
  classical
  choose V hV hxV g hg heq using hf
  let W : Option A → Set M
    | none => Aᶜ
    | some x => V x ∩ U
  have hW (i : Option A) : IsOpen (W i) := by
    cases i with
    | none => exact hA.isOpen_compl
    | some x => exact (hV x).inter hU
  have hcover (y : M) : ∃ i, y ∈ W i := by
    by_cases hy : y ∈ A
    · exact ⟨some ⟨y, hy⟩, hxV ⟨y, hy⟩, hAU hy⟩
    · exact ⟨none, hy⟩
  obtain ⟨ρ, hsm, hlf, hsum, hsub⟩ := partition W hW hcover
  let G : Option A → M → Euclidean k
    | none => fun _ => 0
    | some x => g x
  let term (i : Option A) (y : M) : Euclidean k := ρ i y • G i y
  have hG (i : Option A) (y : M) (hy : y ∈ W i) : MixedSmoothToEuclideanAt B (G i) y := by
    cases i with
    | none => exact mixedSmooth_zero y
    | some x => exact hg x y hy.1
  have hterm (i : Option A) (y : M) : MixedSmoothToEuclideanAt B (term i) y :=
    mixedSmooth_weighted (hsm i) (hG i) (hsub i) y
  have hterm_support (i : Option A) : sectionSupport (term i) ⊆ sectionSupport (ρ i) := by
    apply closure_mono
    intro y hy
    change term i y ≠ 0 at hy
    change ρ i y ≠ 0
    intro hzero
    exact hy (by simp [term, hzero])
  let F (y : M) : Euclidean k := ∑ᶠ i, term i y
  refine ⟨F, mixedSmooth_finsum hterm (hlf.subset hterm_support), ?_, ?_⟩
  · intro x
    have hval (i : Option A) : term i x.val = ρ i x.val • f x := by
      by_cases hz : ρ i x.val = 0
      · simp [term, hz]
      · have hxi := hsub i (subset_closure hz)
        cases i with
        | none => exact (hxi x.property).elim
        | some z =>
          change ρ (some z) x.val • g z x.val = _
          rw [heq z x hxi.1]
    change (∑ᶠ i, term i x.val) = f x
    simp_rw [hval]
    rw [← finsum_smul, hsum x.val, one_smul]
  · let C : Set M := ⋃ x : A, sectionSupport (ρ (some x))
    -- Only the weights indexed by points of A can contribute to F.
    have hCclosed : IsClosed C :=
      (hlf.comp_injective (Option.some_injective A)).isClosed_iUnion (fun _ => isClosed_closure)
    have hCU : C ⊆ U := by
      intro y hy
      obtain ⟨x, hx⟩ := mem_iUnion.mp hy
      exact (hsub (some x) hx).2
    apply (closure_minimal ?_ hCclosed).trans hCU
    intro y hy
    by_contra hyC
    change F y ≠ 0 at hy
    apply hy
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    cases i with
    | none => simp [term, G]
    | some x =>
      have hz : ρ (some x) y = 0 := weight_eq_zero (fun h => hyC (mem_iUnion.mpr ⟨x, h⟩))
      simp [term, hz]

theorem exists_mixed_supported_smooth_extension :
    exists_mixed_supported_smooth_extensionType.{u} := by
  intro n k M _ S A U hA hU hAU f hf
  apply extend_with_partition A U hA hU hAU f hf
  intro W hW hcover
  obtain ⟨ρ, hsm, _, hlf, hsum, hsub⟩ :=
    _root_.Geo06.SmoothPartitions.exists_mixed_smooth_partition S W hW hcover
  exact ⟨ρ, hsm, hlf, hsum, hsub⟩

private theorem uniform_iff_mixed {a : _root_.SmoothManifolds.ModelKind}
    (B : Set (ModelChart n a M)) (g : M → Euclidean k) (x : M) :
    ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) B g x ↔
      MixedSmoothToEuclideanAt ((fun e : ModelChart n a M =>
        (⟨a, e⟩ : MixedModelChartValue n M)) '' B) g x := by
  constructor
  · rintro ⟨hc, he⟩
    refine ⟨hc, ?_⟩
    rintro _ ⟨e, heB, rfl⟩ hxe
    exact he e heB hxe
  · rintro ⟨hc, he⟩
    exact ⟨hc, fun e heB hxe => he ⟨a, e⟩ ⟨e, heB, rfl⟩ hxe⟩

theorem exists_supported_smooth_extension : exists_supported_smooth_extensionType.{u} := by
  intro n k a M _ S A U hA hU hAU f hf
  let B : Set (MixedModelChartValue n M) :=
    (fun e : ModelChart n a M => (⟨a, e⟩ : MixedModelChartValue n M)) '' S.smoothStructure.val
  have hlocal (x : A) : ∃ V : Set M, IsOpen V ∧ x.val ∈ V ∧
      ∃ g : M → Euclidean k, (∀ y ∈ V, MixedSmoothToEuclideanAt B g y) ∧
        ∀ y : A, y.val ∈ V → g y.val = f y := by
    obtain ⟨V, hV, hxV, g, hg, heq⟩ := hf x
    exact ⟨V, hV, hxV, g, fun y hy => (uniform_iff_mixed _ _ _).mp (hg y hy), heq⟩
  obtain ⟨F, hF, heq, hs⟩ := extend_with_partition A U hA hU hAU f hlocal
    (fun W hW hcover => by
      obtain ⟨ρ, ⟨hsm, _, hlf, hsum⟩, hsub⟩ :=
        _root_.Geo06.SmoothPartitions.exists_smooth_partition S W hW hcover
      refine ⟨ρ, ?_, hlf, hsum, hsub⟩
      intro i x
      obtain ⟨hc, he⟩ := (uniform_iff_mixed _ _ _).mp (hsm i x)
      exact ⟨(continuous_apply (0 : Fin 1)).continuousAt.comp hc, he⟩)
  exact ⟨F, fun x => (uniform_iff_mixed _ _ _).mpr (hF x), heq, hs⟩

end Geo06.ClosedSetScalarExtension
