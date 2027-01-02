import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C03_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CategorySections
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.KernelSections
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact

namespace PC2D1.FND06.C03_07
open PC2D1.FND05.SequenceTrees Analytic Spaces ProbabilityTheory Set TopologicalSpace
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [PolishSpace X] [PolishSpace Y]

private theorem mapsPolish : PolishSpace C(Cantor, Y) := by
  let := upgradeIsCompletelyMetrizable Y
  infer_instance

private abbrev Code (Y : Type v) [TopologicalSpace Y] := C(Cantor, Y × Baire)

private theorem injectiveBorel [MeasurableSpace (Code Y)] [BorelSpace (Code Y)] :
    MeasurableSet {f : Code Y | Function.Injective (fun a => (f a).1)} := by
  let bad (n : ℕ) : Set (Code Y × (Cantor × Cantor)) :=
    {p | (p.1 p.2.1).1 = (p.1 p.2.2).1 ∧ p.2.1 n ≠ p.2.2 n}
  have hc (n : ℕ) : IsClosed (Prod.fst '' bad n) := by
    apply isClosedMap_fst_of_compactSpace
    have hd : IsClosed {p : Bool × Bool | p.1 ≠ p.2} := isClosed_discrete _
    refine IsClosed.inter (isClosed_eq ?_ ?_) (hd.preimage
      (show Continuous (fun p : Code Y × (Cantor × Cantor) => (p.2.1 n, p.2.2 n)) by fun_prop))
    all_goals fun_prop
  have he : {f : Code Y | Function.Injective (fun a => (f a).1)} =
      ⋂ n, (Prod.fst '' bad n)ᶜ := by
    ext f
    rw [mem_iInter]
    constructor
    · intro hi n
      rintro ⟨⟨g,a,b⟩,⟨he,hn⟩,rfl⟩
      exact hn (congrFun (hi he) n)
    · intro h a b he
      funext n
      exact Classical.byContradiction fun hn => h n ⟨(f,a,b),⟨he,hn⟩,rfl⟩
  rw [he]
  exact MeasurableSet.iInter fun n => (hc n).measurableSet.compl

private theorem cantorLarge : ¬ Countable Cantor := by
  intro h
  obtain ⟨f,hf⟩ := exists_surjective_nat Cantor
  obtain ⟨n,hn⟩ := hf (fun i => !(f i i))
  have e := congrFun hn n
  change f n n = !(f n n) at e
  cases h' : f n n <;> simp [h'] at e

theorem analyticUncountable {A : Set (X × Y)} (ha : analytic A) :
    analytic {x | ¬ (sectionAt A x).Countable} := by
  obtain ⟨F,hF,rfl⟩ := (C02_01.analytic_iff_closed A).mp ha
  let G (x : X) : Set (Y × Baire) := {p | ((x,p.1),p.2) ∈ F}
  have hc (x : X) : IsClosed (G x) :=
    hF.preimage ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have hs (x : X) : sectionAt (Prod.fst '' F) x = Prod.fst '' G x := by
    ext y
    constructor
    · rintro ⟨⟨⟨x,y⟩,z⟩,hz,h⟩
      cases h
      exact ⟨(y,z), hz, rfl⟩
    · rintro ⟨⟨y,z⟩,hz,rfl⟩
      exact ⟨((x,y),z),hz,rfl⟩
  let D : Set (X × Code Y) := {p | ∀ a, p.2 a ∈ G p.1}
  have hd : IsClosed D := by
    unfold D
    rw [ofPred_forall]
    refine isClosed_iInter fun a => hF.preimage
      (show Continuous (fun p : X × Code Y => ((p.1, (p.2 a).1), (p.2 a).2)) by fun_prop)
  let I := {f : Code Y | Function.Injective (fun a => (f a).1)}
  have he : {x | ¬ (sectionAt (Prod.fst '' F) x).Countable} =
      Prod.fst '' (D ∩ Prod.snd ⁻¹' I) := by
    ext x
    simp only [mem_ofPred_eq, hs]
    constructor
    · intro hu
      obtain ⟨f,hf,hi⟩ := C03_02.closed_witness _ (hc x) hu
      exact ⟨(x,⟨fun a => (f a).val,hf.subtype_val⟩),⟨fun a => (f a).property,hi⟩,rfl⟩
    · rintro ⟨⟨x,f⟩,⟨hm,hi⟩,rfl⟩ h
      apply cantorLarge
      apply countable_univ_iff.mp
      apply (h.preimage (f := fun a => (f a).1) hi).mono
      exact fun a _ => ⟨f a,hm a,rfl⟩
  rw [he]
  let : PolishSpace (Code Y) := mapsPolish
  borelize X
  borelize (Code Y)
  exact C02_01.analytic_projection (C02_01.analytic_of_borel
    (hd.measurableSet.inter (measurable_snd injectiveBorel)))

theorem analyticSize {A : Set (X × Y)} (ha : analytic A) :
    analytic {x | ¬ (sectionAt A x).Countable} ∧
    analytic {x | ¬ IsMeagre (sectionAt A x)} ∧
    ∀ {V : Set Y}, IsOpen V → analytic {x | IsMeagre ((sectionAt A x)ᶜ ∩ V)} :=
  ⟨analyticUncountable ha, CategorySections.analyticNonmeager ha,
    fun hv => CategorySections.analyticComeager ha hv⟩

theorem borelCategory {A : Set (X × Y)}
    (ha : @MeasurableSet _ (borel (X × Y)) A) :
    @MeasurableSet X (borel X) {x | ¬ IsMeagre (sectionAt A x)} ∧
    ∀ {V : Set Y}, IsOpen V →
      @MeasurableSet X (borel X) {x | IsMeagre ((sectionAt A x)ᶜ ∩ V)} :=
  ⟨CategorySections.borelNonmeager ha, fun hv => CategorySections.borelComeager ha hv⟩

theorem measureTests [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] (κ : Kernel X Y) [IsMarkovKernel κ]
    {A : Set (X × Y)} (t : ℝ) :
    (analytic A → analytic {x | t < (κ x).real (sectionAt A x)}) ∧
    (MeasurableSet A → MeasurableSet {x | t < (κ x).real (sectionAt A x)}) :=
  ⟨fun ha => (KernelSections.analyticEvaluation κ ha).2 t,
    fun ha => measurableSet_lt measurable_const (KernelSections.borelEvaluation κ ha)⟩

end PC2D1.FND06.C03_07
