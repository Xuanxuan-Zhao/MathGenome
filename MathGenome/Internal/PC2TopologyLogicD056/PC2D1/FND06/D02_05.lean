import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D02_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C04_06

namespace PC2D1.FND06.D02_05
open Set
universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

private def many (E : X → X → Prop) (A : Set X) : Set X :=
  {x | ({y | E x y} ∩ A).Infinite}

private theorem measurableMany (E : X → X → Prop) (he : Equivalence E)
    (hb : MeasurableSet {p : X × X | E p.1 p.2})
    (hc : ∀ x, Set.Countable {y | E x y}) (A : Set X) (ha : MeasurableSet A) :
    MeasurableSet (many E A) := by
  classical
  obtain ⟨G, _, cg, _, _, hm, horb⟩ := C04_06.generation E he hb hc
  let f (g : G) : X → X := g.val
  have mf (g : G) : Measurable (f g) := (hm _ g.property).1
  have orb (x y) : E x y ↔ ∃ g : G, f g x = y := by
    rw [horb]
    exact ⟨fun ⟨g,h,e⟩ => ⟨⟨g,h⟩,e⟩, fun ⟨g,e⟩ => ⟨_,g.property,e⟩⟩
  have eq : many E A = ⋂ s : Finset G, ⋃ g : G,
      (f g ⁻¹' A) ∩ ⋂ h : s, {x | f g x = f h.val x}ᶜ := by
    ext x
    simp only [many, mem_setOf_eq, mem_iInter, mem_iUnion, mem_inter_iff,
      mem_preimage, mem_compl_iff]
    constructor
    · intro hi s
      obtain ⟨y, ⟨hy,ay⟩, hn⟩ := hi.exists_notMem_finite
        (finite_range (fun h : s => f h.val x))
      obtain ⟨g,rfl⟩ := (orb x y).mp hy
      exact ⟨g,ay,fun h e => hn ⟨h,e.symm⟩⟩
    · intro hit hfin
      let T := {y | E x y} ∩ A
      letI : Fintype T := hfin.fintype
      choose p hp using fun y : T => (orb x y.val).mp y.property.1
      let s := Finset.univ.image p
      obtain ⟨g,ag,hg⟩ := hit s
      let y : T := ⟨f g x,(orb x _).mpr ⟨g,rfl⟩,ag⟩
      exact hg ⟨p y,Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩⟩ (hp y).symm
  rw [eq]
  exact MeasurableSet.iInter fun s => MeasurableSet.iUnion fun g =>
    (ha.preimage (mf g)).inter (MeasurableSet.iInter fun h =>
      (measurableSet_eq_fun (mf g) (mf h.val)).compl)

private theorem sameClass {E : X → X → Prop} (he : Equivalence E) {x y : X}
    (h : E x y) : {z | E x z} = {z | E y z} := by
  ext z
  exact ⟨he.trans (he.symm h), he.trans h⟩

private theorem invariantMany {E : X → X → Prop} (he : Equivalence E) {x y : X}
    (h : E x y) (A : Set X) : x ∈ many E A ↔ y ∈ many E A := by
  simp only [many, mem_setOf_eq, sameClass he h]

private def splitClass (E : X → X → Prop) (A B : Set X) : Set X :=
  A ∩ ((B ∩ many E (A ∩ B)) ∪ (Bᶜ ∩ (many E (A ∩ B))ᶜ))

private theorem keepInfinite {E : X → X → Prop} (he : Equivalence E)
    (A B : Set X) (x : X) (hi : x ∈ many E A) : x ∈ many E (splitClass E A B) := by
  change ({y | E x y} ∩ splitClass E A B).Infinite
  by_cases h : x ∈ many E (A ∩ B)
  · change ({y | E x y} ∩ (A ∩ B)).Infinite at h
    exact h.mono fun y hy => ⟨hy.1,hy.2.1,Or.inl ⟨hy.2.2,
      (invariantMany he hy.1 _).mp h⟩⟩
  · have hf : ({y | E x y} ∩ (A ∩ B)).Finite := not_not.mp h
    change ({y | E x y} ∩ A).Infinite at hi
    apply (hi.diff hf).mono
    intro y hy
    exact ⟨hy.1.1,hy.1.2,Or.inr ⟨fun b => hy.2 ⟨hy.1.1,hy.1.2,b⟩,
      fun hm => h ((invariantMany he hy.1.1 _).mpr hm)⟩⟩

private theorem sameBit {E : X → X → Prop} (he : Equivalence E)
    {A B : Set X} {x y : X} (h : E x y) (hx : x ∈ splitClass E A B)
    (hy : y ∈ splitClass E A B) : x ∈ B ↔ y ∈ B := by
  have e := invariantMany he h (A ∩ B)
  simp only [splitClass, mem_inter_iff, mem_union, mem_compl_iff] at hx hy
  tauto

theorem disappearingMarkers :
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : X → X → Prop),
    Equivalence E → MeasurableSet {p : X × X | E p.1 p.2} →
    (∀ x, Set.Countable {y | E x y}) → (∀ x, Set.Infinite {y | E x y}) →
    ∃ A : ℕ → Set X, Antitone A ∧ (∀ n, MeasurableSet (A n)) ∧
      (∀ n x, ∃ y ∈ A n, E x y) ∧ (⋂ n, A n) = ∅ := by
  intro X m std E he hb hc hi
  obtain ⟨c,mc,_⟩ := C01_02.cantor_embedding X
  let B (n : ℕ) := {x | c x n = false}
  have mb (n) : MeasurableSet (B n) :=
    measurableSet_eq_fun ((measurable_pi_apply n).comp mc.measurable) measurable_const
  let A : ℕ → Set X := Nat.rec univ (fun n s => splitClass E s (B n))
  have down : Antitone A := antitone_nat_of_succ_le fun _ _ h => h.1
  have ma (n) : MeasurableSet (A n) := by
    induction n with
    | zero => exact MeasurableSet.univ
    | succ n ih =>
      have hm := measurableMany E he hb hc _ (ih.inter (mb n))
      exact ih.inter (((mb n).inter hm).union ((mb n).compl.inter hm.compl))
  have inf (n) (x) : ({y | E x y} ∩ A n).Infinite := by
    induction n with
    | zero => exact (hi x).mono fun _ h => ⟨h,mem_univ _⟩
    | succ n ih => exact keepInfinite he (A n) (B n) x ih
  let D := ⋂ n, A n
  have thin (x) : ({y | E x y} ∩ D).Subsingleton := by
    intro y hy z hz
    apply mc.injective
    funext n
    have e := sameBit (A := A n) (B := B n) he (he.trans (he.symm hy.1) hz.1)
      (mem_iInter.mp hy.2 (n+1)) (mem_iInter.mp hz.2 (n+1))
    change c y n = false ↔ c z n = false at e
    cases a : c y n <;> cases b : c z n <;> simp [a,b] at e ⊢
  refine ⟨fun n => A n \ D, fun i j hij _ h => ⟨down hij h.1,h.2⟩,
    fun n => (ma n).diff (MeasurableSet.iInter ma), ?_, ?_⟩
  · intro n x
    obtain ⟨y,⟨h,ha⟩,hn⟩ := (inf n x).exists_notMem_finite (thin x).finite
    exact ⟨y,⟨ha,fun d => hn ⟨h,d⟩⟩,h⟩
  · apply eq_empty_of_forall_notMem
    intro x hx
    exact (mem_iInter.mp hx 0).2 (mem_iInter.mpr fun n => (mem_iInter.mp hx n).1)

end PC2D1.FND06.D02_05
