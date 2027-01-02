import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_04

namespace PC2D1.FND06.D01_02
open PC2D1.FND05.SequenceTrees Projective Spaces D01_01
universe u v

private theorem complement_family {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
    (n : ℕ+) {U : Set (Y × X)} (hu : sigma n U)
    (hs : ∀ A : Set X, sigma n A ↔ ∃ y, A = sectionAt U y) :
    pi n Uᶜ ∧ ∀ A : Set X, pi n A ↔ ∃ y, A = sectionAt Uᶜ y := by
  constructor
  · change sigma n (Uᶜ)ᶜ
    rwa [compl_compl]
  intro A
  change sigma n Aᶜ ↔ _
  rw [hs]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y, (compl_compl A).symm.trans (congrArg (·ᶜ) hy)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y, compl_compl (sectionAt U y)⟩

theorem universal_sigma (X : Type u) (Y : Type v) [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [Uncountable Y] (n : ℕ+) :
    ∃ U : Set (Y × X), sigma n U ∧
      ∀ A : Set X, sigma n A ↔ ∃ y, A = sectionAt U y := by
  induction n generalizing X with
  | one => exact C02_04.universal_analytic X Y
  | succ n ih =>
    borelize X Y
    obtain ⟨U,hu,hs⟩ := ih (X × Baire)
    obtain ⟨hp,hcode⟩ := complement_family n hu hs
    let g : (Y × X) × Baire → Y × X × Baire := fun p => (p.1.1,p.1.2,p.2)
    have hg : Measurable g :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    let V := Prod.fst '' (g ⁻¹' Uᶜ)
    have hv : sigma (n+1) V :=
      (sigma_succ n _).mpr ⟨_, pi_preimage n hg hp, rfl⟩
    refine ⟨V,hv,fun A => ⟨?_,?_⟩⟩
    · intro ha
      obtain ⟨F,hF,rfl⟩ := (sigma_succ n A).mp ha
      obtain ⟨y,rfl⟩ := (hcode F).mp hF
      refine ⟨y, ?_⟩
      ext x
      constructor
      · rintro ⟨⟨x,z⟩,hz,rfl⟩
        exact ⟨((y,x),z),hz,rfl⟩
      · rintro ⟨⟨⟨a,b⟩,z⟩,hz,he⟩
        change (a,b) = (y,x) at he
        cases he
        exact ⟨(x,z),hz,rfl⟩
    · rintro ⟨y,rfl⟩
      exact sigma_preimage (n+1) (f := fun x : X => (y,x))
        (measurable_const.prodMk measurable_id) hv

theorem universal_pi (X : Type u) (Y : Type v) [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [Uncountable Y] (n : ℕ+) :
    ∃ U : Set (Y × X), pi n U ∧
      ∀ A : Set X, pi n A ↔ ∃ y, A = sectionAt U y := by
  obtain ⟨U,hu,hs⟩ := universal_sigma X Y n
  exact ⟨_,complement_family n hu hs⟩

theorem exact_sigma (X : Type u) [TopologicalSpace X] [PolishSpace X] [Uncountable X]
    (n : ℕ+) : ∃ A : Set X, sigma n A ∧ ¬ pi n A := by
  borelize X
  obtain ⟨U,hu,hs⟩ := universal_sigma X X n
  let D : Set X := {x | (x,x) ∈ U}
  refine ⟨D,sigma_preimage n (f := fun x : X => (x,x))
    (measurable_id.prodMk measurable_id) hu, ?_⟩
  intro h
  obtain ⟨y,hy⟩ := (hs Dᶜ).mp h
  have he : y ∉ D ↔ y ∈ D := Set.ext_iff.mp hy y
  exact iff_not_self he.symm

theorem strictness (X : Type u) [TopologicalSpace X] [PolishSpace X] [Uncountable X]
    (n : ℕ+) :
    ({A : Set X | delta n A} ⊂ {A | sigma n A}) ∧
    ({A : Set X | sigma n A} ⊂ {A | delta (n+1) A}) ∧
    ({A : Set X | delta n A} ⊂ {A | pi n A}) ∧
    ({A : Set X | pi n A} ⊂ {A | delta (n+1) A}) := by
  obtain ⟨A,ha,hna⟩ := exact_sigma X n
  have hb : pi n Aᶜ := by
    change sigma n (Aᶜ)ᶜ
    rwa [compl_compl]
  simp only [Set.ssubset_def, Set.setOf_subset_setOf]
  exact ⟨⟨fun _ h => h.1, fun h => hna (h A ha).2⟩,
    ⟨fun _ h => promotion n (.inl h), fun h => hna (h Aᶜ (promotion n (.inr hb)))⟩,
    ⟨fun _ h => h.2, fun h => hna (h Aᶜ hb).1⟩,
    ⟨fun _ h => promotion n (.inr h), fun h => hna (h A (promotion n (.inl ha)))⟩⟩

private theorem baire_uncountable : Uncountable Baire := by
  constructor
  intro hc
  obtain ⟨f,hf⟩ := exists_surjective_nat Baire
  obtain ⟨i,hi⟩ := hf (fun j => f j j + 1)
  exact Nat.ne_of_lt (Nat.lt_succ_self (f i i)) (congrFun hi i)

private theorem tagged (n : ℕ+) {A : Set Baire} (h : sigma n A) (i : ℕ) :
    sigma n {p : ℕ × Baire | p.1 = i ∧ p.2 ∈ A} := by
  let S : Set (ℕ × Baire) := {p | p.1 = i}
  have hs : sigma n S := by
    clear h
    induction n with
    | one => exact C02_01.analytic_of_borel (measurable_fst (measurableSet_singleton i))
    | succ m ih => exact (promotion m (.inl ih)).1
  change sigma n (S ∩ (Prod.snd ⁻¹' A))
  rw [Set.inter_eq_iInter]
  apply sigma_iInter
  intro b
  cases b
  · exact sigma_preimage n measurable_snd h
  · exact hs

theorem countable_union_example :
  ∃ F : ℕ → Set (ℕ × Baire),
    (∀ i, projective (F i) ∧ F i ⊆ {p | p.1 = i}) ∧
    (∀ n : ℕ+, sigma n (sectionAt (⋃ i, F i) (n.val - 1)) ∧
      ¬ pi n (sectionAt (⋃ i, F i) (n.val - 1))) ∧
    ¬ projective (⋃ i, F i) := by
  letI := baire_uncountable
  choose A ha using exact_sigma Baire
  let level : ℕ → ℕ+ := fun i => ⟨i+1,Nat.succ_pos i⟩
  let F : ℕ → Set (ℕ × Baire) := fun i => {p | p.1 = i ∧ p.2 ∈ A (level i)}
  have slices (n : ℕ+) : sectionAt (⋃ i, F i) (n.val - 1) = A n := by
    have hn : level (n.val - 1) = n := Subtype.ext (Nat.sub_add_cancel n.pos)
    ext x
    simp [sectionAt,F,hn]
  refine ⟨F,fun i => ⟨⟨level i,.inl (tagged _ (ha _).1 i)⟩,fun _ h => h.1⟩,?_,?_⟩
  · intro n
    rw [slices]
    exact ha n
  · rintro ⟨n,h⟩
    have hp := (promotion n h).2
    have hs : pi (n+1) (sectionAt (⋃ i, F i) ((n+1).val - 1)) :=
      pi_preimage (n+1) (f := fun x : Baire => ((n+1).val - 1,x))
        (measurable_const.prodMk measurable_id) hp
    rw [slices] at hs
    exact (ha _).2 hs

end PC2D1.FND06.D01_02
