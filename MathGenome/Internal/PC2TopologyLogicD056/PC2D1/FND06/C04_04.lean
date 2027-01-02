import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GraphDichotomy
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_09

namespace PC2D1.FND06
open PC2D1.FND05.SequenceTrees Topology
universe u

private theorem cantorPerfect : PerfectSpace Cantor := by
  refine ⟨preperfect_iff_nhds.mpr ?_⟩
  intro x _ U hU
  obtain ⟨V,hVU,ho,hx⟩ := mem_nhds_iff.mp hU
  obtain ⟨_, ⟨z,n,rfl⟩, hz, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx ho
  let y : Cantor := Function.update x n (!x n)
  refine ⟨y, ⟨hVU (hsub (PiNat.mem_cylinder_iff.mpr ?_)), Set.mem_univ _⟩, ?_⟩
  · intro i hi
    exact (Function.update_of_ne hi.ne _ _).trans (PiNat.mem_cylinder_iff.mp hz i hi)
  · intro he
    have := congrFun he n
    simp [y] at this

private theorem coanalyticPreimage {A B : Type*} [TopologicalSpace A] [PolishSpace A]
    [TopologicalSpace B] [PolishSpace B] {s : Set B} {f : A → B}
    (hf : Continuous f) (hs : Analytic.coanalytic s) : Analytic.coanalytic (f ⁻¹' s) := by
  borelize A B
  exact C02_01.analytic_preimage (A := sᶜ) hf.measurable hs

theorem howManyClasses {X : Type u} [TopologicalSpace X] [PolishSpace X] (E : Setoid X)
    (hE : Analytic.coanalytic {p : X × X | E.r p.1 p.2}) :
    (¬ Countable (Quotient E) ↔
      ∃ f : Cantor → X, IsEmbedding f ∧ ∀ x y, x ≠ y → ¬ E.r (f x) (f y)) := by
  obtain ⟨s,hs⟩ := GZero.exists_admissible
  let R : Set (X × X) := {p | E.r p.1 p.2}
  constructor
  · intro hu
    have hd := GraphDichotomy.dichotomy hs (G := Rᶜ) hE
      (fun x h => h (E.iseqv.refl x)) (fun _ _ h e => h (E.iseqv.symm e))
    have hn : ¬ ∃ c : X → ℕ, (∀ i, @MeasurableSet X (borel X) {x | c x = i}) ∧
        ∀ x y, (x,y) ∈ Rᶜ → c x ≠ c y := by
      rintro ⟨c, -, hc⟩
      apply hu
      apply Function.Injective.countable (f := fun q : Quotient E => c q.out)
      intro a b hab
      have he : E.r a.out b.out := by
        by_contra h
        exact hc _ _ h hab
      exact a.out_eq.symm.trans ((Quotient.sound he).trans b.out_eq)
    obtain ⟨f,hf,hedge⟩ := hd.mp hn
    have : PolishSpace Cantor := by
      let : MetricSpace Cantor := PiNat.metricSpace (E := fun _ => Bool)
      infer_instance
    let P : Set (Cantor × Cantor) := {p | E.r (f p.1) (f p.2)}
    have hp : Analytic.coanalytic P :=
      coanalyticPreimage (f := fun p : Cantor × Cantor => (f p.1, f p.2))
        ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd)) hE
    have hm : IsMeagre P := by
      apply (CategoryInProduct.sections (Regularity.coanalytic_baire hp)).mpr
      apply Filter.Eventually.of_forall
      intro x
      have hx : Analytic.coanalytic (Spaces.sectionAt P x) :=
        coanalyticPreimage (f := fun y => (x,y)) (continuous_const.prodMk continuous_id) hp
      apply GZero.independent_meagre hs (Regularity.coanalytic_baire hx)
      intro y hy z hz he
      exact hedge y z he (E.iseqv.trans (E.iseqv.symm hy) hz)
    have := cantorPerfect
    obtain ⟨g,hg,hpair⟩ := independent_points Pᶜ hm
    have hi : Function.Injective (f ∘ g) := by
      intro x y h
      by_contra hne
      change f (g x) = f (g y) at h
      exact hpair x y hne (show E.r (f (g x)) (f (g y)) by rw [h])
    exact ⟨f ∘ g, ((hf.comp hg.continuous).isClosedEmbedding hi).isEmbedding, hpair⟩
  · rintro ⟨f, -, hpair⟩ hcount
    have hi : Function.Injective (fun x => Quotient.mk E (f x)) := by
      intro x y he
      by_contra hne
      exact hpair x y hne (Quotient.exact he)
    have : Countable Cantor := hi.countable
    apply GZero.no_countable_borel_coloring hs (ι := Cantor)
    borelize Cantor
    refine ⟨id, fun i => isClosed_singleton.measurableSet, ?_⟩
    rintro x y ⟨n, -, -, h, -⟩ he
    exact h (congrFun he n)

end PC2D1.FND06
