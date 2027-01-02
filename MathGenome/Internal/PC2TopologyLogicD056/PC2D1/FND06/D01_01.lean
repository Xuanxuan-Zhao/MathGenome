import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Projective
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01

namespace PC2D1.FND06.D01_01
open PC2D1.FND05.SequenceTrees Projective C02_01 Set
universe u v w
variable {X : Type u} [TopologicalSpace X] [PolishSpace X]
variable {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]

omit [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y] in
private theorem mem_proj {F : Set (X × Y)} {x : X} :
    x ∈ Prod.fst '' F ↔ ∃ y, (x,y) ∈ F := by
  constructor
  · rintro ⟨⟨x,y⟩, h, rfl⟩
    exact ⟨y,h⟩
  · rintro ⟨y,h⟩
    exact ⟨(x,y),h,rfl⟩

section
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

theorem sigma_preimage (n : ℕ+) {f : X → Y} {A : Set Y}
    (hf : Measurable f) (ha : sigma n A) : sigma n (f ⁻¹' A) := by
  induction n generalizing X Y with
  | one => exact analytic_preimage hf ha
  | succ n ih =>
    obtain ⟨F,hF,rfl⟩ := (sigma_succ n _).mp ha
    let g : X × Baire → Y × Baire := fun p => (f p.1,p.2)
    have hg : Measurable g := (hf.comp measurable_fst).prodMk measurable_snd
    refine (sigma_succ n _).mpr ⟨g ⁻¹' F, ih (A := Fᶜ) hg hF, ?_⟩
    ext x
    rw [mem_preimage, mem_proj, mem_proj]
    rfl

theorem pi_preimage (n : ℕ+) {f : X → Y} {A : Set Y}
    (hf : Measurable f) (ha : pi n A) : pi n (f ⁻¹' A) :=
  sigma_preimage n (A := Aᶜ) hf ha

theorem delta_preimage (n : ℕ+) {f : X → Y} {A : Set Y}
    (hf : Measurable f) (ha : delta n A) : delta n (f ⁻¹' A) :=
  ⟨sigma_preimage n hf ha.1, pi_preimage n hf ha.2⟩
end

private theorem pi_cont (n : ℕ+) {f : X → Y} {A : Set Y}
    (hf : Continuous f) (ha : pi n A) : pi n (f ⁻¹' A) := by
  borelize X Y
  exact pi_preimage n hf.measurable ha

private theorem dummy (n : ℕ+) {A : Set X} (ha : pi n A) : sigma (n+1) A := by
  refine (sigma_succ n _).mpr ⟨Prod.fst ⁻¹' A, pi_cont n continuous_fst ha, ?_⟩
  ext x
  simp [mem_proj]

private theorem raiseSigma (n : ℕ+) {A : Set X} (ha : sigma n A) : sigma (n+1) A := by
  induction n generalizing X with
  | one =>
    obtain ⟨F,hF,rfl⟩ := (analytic_iff_closed A).mp ha
    borelize X
    exact (sigma_succ 1 _).mpr ⟨F, analytic_of_borel hF.measurableSet.compl, rfl⟩
  | succ n ih =>
    obtain ⟨F,hF,rfl⟩ := (sigma_succ n _).mp ha
    exact (sigma_succ (n+1) _).mpr ⟨F, ih (A := Fᶜ) hF, rfl⟩

theorem promotion (n : ℕ+) {A : Set X} (ha : sigma n A ∨ pi n A) : delta (n+1) A := by
  rcases ha with h|h
  · exact ⟨raiseSigma n h, dummy n (A := Aᶜ) (by
      change sigma n (Aᶜ)ᶜ
      rwa [compl_compl])⟩
  · exact ⟨dummy n h, raiseSigma n (A := Aᶜ) h⟩

private theorem sigma_empty (n : ℕ+) : sigma n (∅ : Set X) := by
  induction n with
  | one => exact analytic_empty
  | succ n ih => exact raiseSigma n ih

theorem sigma_projection (n : ℕ+) {F : Set (X × Y)} (h : sigma n F) :
    sigma n (Prod.fst '' F) := by
  cases isEmpty_or_nonempty Y with
  | inl he =>
    rw [eq_empty_of_isEmpty F, image_empty]
    exact sigma_empty n
  | inr hn =>
    induction n with
    | one => exact analytic_projection h
    | succ n _ =>
      obtain ⟨G,hG,rfl⟩ := (sigma_succ n _).mp h
      obtain ⟨g,hg,hs⟩ := PolishSpace.exists_nat_nat_continuous_surjective (Y × Baire)
      let f : X × Baire → (X × Y) × Baire := fun p => ((p.1,(g p.2).1),(g p.2).2)
      have hc : Continuous f :=
        (continuous_fst.prodMk (hg.comp continuous_snd).fst).prodMk (hg.comp continuous_snd).snd
      refine (sigma_succ n _).mpr ⟨f ⁻¹' G, pi_cont n hc hG, ?_⟩
      ext x
      simp only [mem_proj, mem_preimage, f]
      constructor
      · rintro ⟨y,b,hb⟩
        obtain ⟨a,ha⟩ := hs (y,b)
        exact ⟨a, by simpa only [ha] using hb⟩
      · rintro ⟨a,ha⟩
        exact ⟨_,_,ha⟩

section
variable {ι : Type w} [Countable ι]

private theorem countable_ops (n : ℕ+) :
    (∀ {A : ι → Set X}, (∀ i, sigma n (A i)) → sigma n (⋃ i, A i)) ∧
    (∀ {A : ι → Set X}, (∀ i, sigma n (A i)) → sigma n (⋂ i, A i)) := by
  induction n generalizing X with
  | one => exact ⟨fun h => analytic_iUnion h, fun h => analytic_iInter h⟩
  | succ n ih =>
    constructor
    · intro A h
      choose F hF he using fun i => (sigma_succ n _).mp (h i)
      refine (sigma_succ n _).mpr ⟨⋃ i, F i, ?_, ?_⟩
      · change sigma n (⋃ i, F i)ᶜ
        rw [compl_iUnion]
        exact (ih (X := X × Baire)).2 hF
      · simp only [image_iUnion, he]
    · intro A h
      choose F hF he using fun i => (sigma_succ n _).mp (h i)
      obtain ⟨g,hg,hs⟩ := PolishSpace.exists_nat_nat_continuous_surjective (ι → Baire)
      let f : ι → X × Baire → X × Baire := fun i p => (p.1,g p.2 i)
      have hc (i : ι) : Continuous (f i) :=
        continuous_fst.prodMk ((continuous_apply i).comp (hg.comp continuous_snd))
      refine (sigma_succ n _).mpr ⟨⋂ i, f i ⁻¹' F i, ?_, ?_⟩
      · change sigma n (⋂ i, f i ⁻¹' F i)ᶜ
        rw [compl_iInter]
        apply (ih (X := X × Baire)).1
        exact fun i => pi_cont n (hc i) (hF i)
      · ext x
        simp only [mem_iInter, he, mem_proj, mem_preimage, f]
        constructor
        · intro hx
          choose b hb using hx
          obtain ⟨a,ha⟩ := hs b
          exact ⟨a, by rw [ha]; exact hb⟩
        · rintro ⟨a,ha⟩ i
          exact ⟨_,ha i⟩

end

theorem sigma_iUnion (n : ℕ+) {ι : Type w} [Countable ι] {A : ι → Set X} (h : ∀ i, sigma n (A i)) :
    sigma n (⋃ i, A i) :=
  (countable_ops (ι := ι) (X := X) n).1 h

theorem pi_iUnion (n : ℕ+) {ι : Type w} [Countable ι] {A : ι → Set X} (h : ∀ i, pi n (A i)) :
    pi n (⋃ i, A i) :=
  by
    change sigma n (⋃ i, A i)ᶜ
    rw [compl_iUnion]
    exact (countable_ops (ι := ι) (X := X) n).2 h

theorem delta_iUnion (n : ℕ+) {ι : Type w} [Countable ι] {A : ι → Set X} (h : ∀ i, delta n (A i)) :
    delta n (⋃ i, A i) :=
  ⟨sigma_iUnion n (fun i => (h i).1), pi_iUnion n (fun i => (h i).2)⟩

theorem sigma_iInter (n : ℕ+) {ι : Type w} [Countable ι] {A : ι → Set X} (h : ∀ i, sigma n (A i)) :
    sigma n (⋂ i, A i) :=
  (countable_ops (ι := ι) (X := X) n).2 h

theorem pi_iInter (n : ℕ+) {ι : Type w} [Countable ι] {A : ι → Set X} (h : ∀ i, pi n (A i)) :
    pi n (⋂ i, A i) :=
  by
    change sigma n (⋂ i, A i)ᶜ
    rw [compl_iInter]
    exact (countable_ops (ι := ι) (X := X) n).1 h

theorem delta_iInter (n : ℕ+) {ι : Type w} [Countable ι] {A : ι → Set X} (h : ∀ i, delta n (A i)) :
    delta n (⋂ i, A i) :=
  ⟨sigma_iInter n (fun i => (h i).1), pi_iInter n (fun i => (h i).2)⟩

private theorem baire_equiv (Y : Type v) [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Uncountable Y] : Nonempty (Y ≃ᵐ Baire) := by
  obtain ⟨g,_,hs⟩ := PolishSpace.exists_nat_nat_continuous_surjective Y
  have hu : ¬ Countable Baire := by
    intro h
    have hr := countable_range g
    rw [hs.range_eq] at hr
    exact not_countable (countable_univ_iff.mp hr)
  obtain ⟨e⟩ := C03_02.uncountable_equiv_cantor Y not_countable
  obtain ⟨d⟩ := C03_02.uncountable_equiv_cantor Baire hu
  exact ⟨e.trans d.symm⟩

private theorem changeWitness {Z : Type w} (g : Y → Z) (hs : Function.Surjective g)
    (F : Set (X × Z)) :
    Prod.fst '' F = Prod.fst '' ((fun p : X × Y => (p.1,g p.2)) ⁻¹' F) := by
  ext x
  simp only [mem_proj, mem_preimage]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := hs z
    exact ⟨y,hz⟩
  · rintro ⟨y,hy⟩
    exact ⟨_,hy⟩

theorem sigma_witness [Uncountable Y] (n : ℕ+) (A : Set X) :
    sigma (n+1) A ↔ ∃ F : Set (X × Y), pi n F ∧ A = Prod.fst '' F := by
  borelize X Y
  obtain ⟨e⟩ := baire_equiv Y
  rw [sigma_succ]
  constructor
  · rintro ⟨F,hF,rfl⟩
    exact ⟨_, pi_preimage n (measurable_fst.prodMk (e.measurable.comp measurable_snd)) hF,
      changeWitness e e.surjective F⟩
  · rintro ⟨F,hF,rfl⟩
    exact ⟨_, pi_preimage n (measurable_fst.prodMk (e.symm.measurable.comp measurable_snd)) hF,
      changeWitness e.symm e.symm.surjective F⟩

theorem analytic_witness [Uncountable Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] (A : Set X) :
    sigma 1 A ↔ ∃ F : Set (X × Y), MeasurableSet F ∧ A = Prod.fst '' F := by
  obtain ⟨e⟩ := baire_equiv Y
  rw [sigma_one, analytic_iff_closed]
  constructor
  · rintro ⟨F,hF,rfl⟩
    exact ⟨_, hF.measurableSet.preimage (measurable_fst.prodMk (e.measurable.comp measurable_snd)),
      changeWitness e e.surjective F⟩
  · rintro ⟨F,hF,rfl⟩
    exact analytic_projection (analytic_of_borel hF)

end PC2D1.FND06.D01_01
