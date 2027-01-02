import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C05_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RetainedPoints
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_02

namespace PC2D1.FND06.C05_03
open Spaces Set
universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]

/-- Read the retained graph along a measurable choice of valid indices. -/
private theorem readGraph {G : Set (X × ℕ × Y)} (hg : MeasurableSet G)
    {S : Set X} (hs : MeasurableSet S) (i : S → ℕ) (hi : Measurable i)
    (hu : ∀ x : S, ∃! y, (x.val,i x,y) ∈ G) :
    ∃ f : S → Y, Measurable f ∧ ∀ x y, f x = y ↔ (x.val,i x,y) ∈ G := by
  let := hs.standardBorel
  choose f hf using fun x => (hu x).exists
  have eq (x : S) (y : Y) : f x = y ↔ (x.val,i x,y) ∈ G :=
    ⟨fun h => h ▸ hf x, fun h => (hu x).unique (hf x) h⟩
  refine ⟨f, (C02_02.graph_test f).mpr ?_, eq⟩
  refine ((C02_02.borel_iff _).mp ?_).1
  have he : {p : S × Y | f p.1 = p.2} =
      (fun p : S × Y => (p.1.val,i p.1,p.2)) ⁻¹' G := by
    ext p
    exact eq _ _
  rw [he]
  exact hg.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk
    ((hi.comp measurable_fst).prodMk measurable_snd))

theorem enumeration (P : Set (X × Y)) (hp : MeasurableSet P)
    (hc : ∀ x, (sectionAt P x).Countable) :
    ∃ (D : ℕ → Set X) (f : ∀ n, D n → Y),
      (∀ n, MeasurableSet (D n)) ∧ (∀ n, Measurable (f n)) ∧
      ∀ x y, (x,y) ∈ P ↔ ∃ n, ∃ h : x ∈ D n, f n ⟨x,h⟩ = y := by
  obtain ⟨A,G,ha,hg,hu,hsub,hcov,_⟩ := RetainedPoints.retained P hp hc
  let D : ℕ → Set X := fun n => {x | (x,n) ∈ A}
  have hd (n) : MeasurableSet (D n) := ha.preimage (measurable_id.prodMk measurable_const)
  choose f hf he using fun n => readGraph hg (hd n) (fun _ => n) measurable_const
    (fun x => (hu x.val n).mp x.property)
  refine ⟨D,f,hd,hf,fun x y => ⟨fun h => ?_,?_⟩⟩
  · obtain ⟨n,hn⟩ := hcov x y h
    exact ⟨n,(hsub x n y hn).1,(he n _ y).mpr hn⟩
  · rintro ⟨n,h,hy⟩
    exact (hsub x n y ((he n ⟨x,h⟩ y).mp hy)).2

theorem uniformization (P : Set (X × Y)) (hp : MeasurableSet P)
    (hc : ∀ x, (sectionAt P x).Countable) :
    MeasurableSet (dom P) ∧ ∃ f : dom P → Y, Measurable f ∧ ∀ x, (x.val,f x) ∈ P := by
  classical
  obtain ⟨A,G,ha,hg,hu,hsub,hcov,_⟩ := RetainedPoints.retained P hp hc
  have avail (x : dom P) : ∃ n, (x.val,n) ∈ A := by
    obtain ⟨y,hy⟩ := x.property
    obtain ⟨n,hn⟩ := hcov x.val y hy
    exact ⟨n,(hsub _ _ _ hn).1⟩
  have hd : MeasurableSet (dom P) := by
    have he : dom P = ⋃ n : ℕ, {x | (x,n) ∈ A} := by
      ext x
      rw [mem_iUnion]
      refine ⟨fun h => avail ⟨x,h⟩,?_⟩
      rintro ⟨n,hn⟩
      obtain ⟨y,hy,_⟩ := (hu x n).mp hn
      exact ⟨y,(hsub _ _ _ hy).2⟩
    rw [he]
    exact MeasurableSet.iUnion fun n => ha.preimage (measurable_id.prodMk measurable_const)
  let i (x : dom P) := Nat.find (avail x)
  have hi : Measurable i := measurable_find avail fun n =>
    ha.preimage (measurable_subtype_coe.prodMk measurable_const)
  obtain ⟨f,hf,he⟩ := readGraph hg hd i hi fun x =>
    (hu _ _).mp (Nat.find_spec (avail x))
  exact ⟨hd,f,hf,fun x => (hsub _ _ _ ((he x _).mp rfl)).2⟩

theorem rightInverse (f : X → Y) (hf : Measurable f)
    (hc : ∀ y, (f ⁻¹' {y}).Countable) :
    MeasurableSet (Set.range f) ∧
      ∃ g : Set.range f → X, Measurable g ∧ ∀ y, f (g y) = y.val := by
  exact uniformization {p : Y × X | f p.2 = p.1}
    (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst) hc

end PC2D1.FND06.C05_03
