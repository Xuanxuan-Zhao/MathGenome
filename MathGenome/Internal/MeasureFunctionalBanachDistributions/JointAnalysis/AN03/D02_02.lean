import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.FiniteEssentialSup

open Set MeasureTheory D11.Ch20.PairingNormEndpoint
open scoped ENNReal
universe u v

namespace JointAnalysis.AN03.D02_02
open D02_01

variable {X : Type u} [MeasurableSpace X] (μ : Measure X)

theorem strictlyLocalizable_of_SigmaFinite (h : SigmaFinite μ) :
    strictlyLocalizable μ := by
  obtain ⟨F, hF, hcover⟩ := (D02_01.sigmaFinite_iff μ).mp h
  let P (i : ULift.{u} ℕ) := disjointed F i.down
  have hm (i) : MeasurableSet (P i) :=
    MeasurableSet.disjointed (fun n => (hF n).1) i.down
  have hd : Pairwise (fun i j => Disjoint (P i) (P j)) :=
    fun i j hij => disjoint_disjointed F (fun he => hij (ULift.ext he))
  have hc : (⋃ i, P i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := mem_iUnion.mp
      (show x ∈ ⋃ n, disjointed F n by rw [iUnion_disjointed, hcover]; trivial)
    exact mem_iUnion.mpr ⟨⟨n⟩, hn⟩
  have split (E : Set X) : (⋃ i, E ∩ P i) = E := by rw [← inter_iUnion, hc, inter_univ]
  refine ⟨_, P, fun i => ⟨hm i,
    (measure_mono (disjointed_subset F i.down)).trans_lt (hF i.down).2⟩, hd, hc, ?_, ?_⟩
  · intro E
    refine ⟨fun m i => m.inter (hm i), fun m => ?_⟩
    exact split E ▸ MeasurableSet.iUnion m
  · intro E m
    exact congrArg μ (split E).symm |>.trans (measure_iUnion
      (fun i j hij => (hd hij).mono inter_subset_right inter_subset_right)
      (fun i => m.inter (hm i)))

variable {ι : Type v} {P : ι → Set X}

theorem null_of_piecewise_null (h : strictDecomposition μ P)
    {E : Set X} (m : MeasurableSet E) (hz : ∀ i, μ (E ∩ P i) = 0) : μ E = 0 := by
  rw [h.2.2.2.2 E m]
  simp [hz]

theorem semifinite_of_strictDecomposition (h : strictDecomposition μ P) :
    semifinite μ := by
  apply (D02_01.semifinite_iff μ).mpr
  intro E m hinf
  have hp : ∃ i, 0 < μ (E ∩ P i) := by
    by_contra! hn
    have hz := null_of_piecewise_null μ h m (fun i => nonpos_iff_eq_zero.mp (hn i))
    exact ENNReal.top_ne_zero (hinf.symm.trans hz)
  obtain ⟨i, hi⟩ := hp
  exact ⟨_, inter_subset_left, m.inter (h.1 i).1, hi,
    (measure_mono inter_subset_right).trans_lt (h.1 i).2⟩

theorem localizable_of_strictlyLocalizable (hs : strictlyLocalizable μ) :
    localizable μ := by
  obtain ⟨I, Q, h⟩ := hs
  refine ⟨semifinite_of_strictDecomposition μ h, ?_⟩
  intro A mA
  let B (i : I) := (fun E : Set X => E ∩ Q i) '' A
  have localSup (i : I) : ∃ G, G ⊆ Q i ∧ essentialSup μ (B i) G := by
    have mb : ∀ E ∈ B i, MeasurableSet E := by
      rintro _ ⟨E, he, rfl⟩
      exact (mA E he).inter (h.1 i).1
    have sb : ∀ E ∈ B i, E ⊆ Q i := by
      rintro _ ⟨E, he, rfl⟩
      exact inter_subset_right
    obtain ⟨G, hg, sg, _⟩ := FiniteEssentialSup.exists_essentialSup μ (Q i)
      (h.1 i).1 (h.1 i).2 (B i) mb sb
    exact ⟨G, hg, sg⟩
  choose G sub sup using localSup
  let U := ⋃ i, G i
  have slice (i : I) : U ∩ Q i = G i := by
    apply Subset.antisymm _ (subset_inter (subset_iUnion G i) (sub i))
    rintro x ⟨hx, hi⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases e : j = i
    · exact e ▸ hj
    exact (disjoint_left.mp (h.2.1 e) (sub j hj) hi).elim
  have mU : MeasurableSet U := (h.2.2.2.1 U).mpr fun i => by
    rw [slice]
    exact (sup i).1
  refine ⟨U, mU, ?_, ?_⟩
  · intro E he
    apply null_of_piecewise_null μ h ((mA E he).diff mU)
    intro i
    apply measure_mono_null _ ((sup i).2.1 (E ∩ Q i) ⟨E, he, rfl⟩)
    exact fun x hx => ⟨⟨hx.1.1, hx.2⟩, fun hg => hx.1.2 (subset_iUnion G i hg)⟩
  · intro H mH upper
    apply null_of_piecewise_null μ h (mU.diff mH)
    intro i
    have hu : ∀ E ∈ B i, essentialLE μ E H := by
      rintro _ ⟨E, he, rfl⟩
      apply measure_mono_null _ (upper E he)
      exact fun x hx => ⟨hx.1.1, hx.2⟩
    apply measure_mono_null _ ((sup i).2.2 H mH hu)
    exact fun x hx => ⟨(slice i ▸ (show x ∈ U ∩ Q i from ⟨hx.1.1, hx.2⟩)), hx.1.2⟩

theorem semifinite_of_localizable (h : localizable μ) : semifinite μ := h.1

theorem locallyDetermined_of_strictlyLocalizable (hs : strictlyLocalizable μ) :
    locallyDetermined μ := by
  obtain ⟨I, Q, h⟩ := hs
  exact ⟨semifinite_of_strictDecomposition μ h, fun E test =>
    (h.2.2.2.1 E).mpr fun i => test (Q i) (h.1 i).1 (h.1 i).2⟩

end JointAnalysis.AN03.D02_02
