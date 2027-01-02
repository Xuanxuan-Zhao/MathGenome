import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DiagonalSelector
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01

namespace PC2D1.FND06.DiagonalSelector
open FND05.SequenceTrees Analytic Spaces C02_09 C02_01 Set Classical

private theorem entry_meas (n m : ℕ) : Measurable (fun c => entry c n m) :=
  measurable_pi_lambda fun s => measurable_pi_apply (Encodable.encode (n,m,s))

theorem validity : coanalytic codes := by
  have he : codesᶜ = ⋃ n, ⋃ m, (fun c => entry c n m) ⁻¹' validᶜ := by
    ext c
    simp [codes]
  change analytic codesᶜ
  rw [he]
  exact analytic_iUnion fun n => analytic_iUnion fun m =>
    analytic_preimage (entry_meas n m) C02_09.validity

theorem represent (b : ℕ → Set Baire) (hb : BasisList b) (f : Baire → Baire)
    (hf : Measurable f) :
    ∃ c ∈ codes, (∀ n m, decode b (entry c n m) = {x | f x n = m}) ∧ evaluate b c = f := by
  have h (n m : ℕ) : ∃ t ∈ valid, decode b t = {x | f x n = m} := by
    apply (exhaustion b hb _).mp
    rw [← BorelSpace.measurable_eq (α := Baire)]
    exact measurableSet_eq_fun ((measurable_pi_apply n).comp hf) measurable_const
  choose t ht hd using h
  let c : Baire := fun i =>
    let a := Function.invFun (Encodable.encode (α := ℕ × ℕ × Word ℕ)) i
    t a.1 a.2.1 a.2.2
  have e (n m : ℕ) : entry c n m = t n m := by
    funext s
    simp only [entry, c, Function.leftInverse_invFun Encodable.encode_injective (n,m,s)]
  have d (n m : ℕ) : decode b (entry c n m) = {x | f x n = m} := by rw [e, hd]
  refine ⟨c, fun n m => e n m ▸ ht n m, d, ?_⟩
  funext x n
  have ex : ∃ m, x ∈ decode b (entry c n m) := ⟨f x n, by rw [d]; exact rfl⟩
  simp only [evaluate, dite_eq_left ex]
  have hx := Nat.find_spec ex
  rw [d] at hx
  exact Eq.symm hx

private abbrev X := Baire × Baire

private theorem au {A B : Set X} (ha : analytic A) (hb : analytic B) :
    analytic (A ∪ B) := by
  have e : A ∪ B = ⋃ i : Bool, if i then A else B := by ext; simp [or_comm]
  rw [e]
  exact analytic_iUnion fun i => by cases i <;> assumption

private theorem ai {A B : Set X} (ha : analytic A) (hb : analytic B) :
    analytic (A ∩ B) := by
  have e : A ∩ B = ⋂ i : Bool, if i then A else B := by ext; simp [and_comm]
  rw [e]
  exact analytic_iInter fun i => by cases i <;> assumption

theorem graph (b : ℕ → Set Baire) (hb : BasisList b) : coanalytic (diagonal b) := by
  let T (n m : ℕ) (v : Bool) : Set X :=
    (fun p : X => (entry p.1 n m, p.1)) ⁻¹' test b v
  let N (n m : ℕ) : Set X := {p | p.2 n ≠ m}
  obtain ⟨ht,hf,_,hiff⟩ := membership b hb
  have atest (n m : ℕ) (v : Bool) : analytic (T n m v) :=
    analytic_preimage (((entry_meas n m).comp measurable_fst).prodMk measurable_fst)
      (by cases v <;> assumption)
  have an (n m : ℕ) : analytic (N n m) :=
    analytic_of_borel (measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_snd)
      (measurable_const (a := m))).compl
  let bad (n : ℕ) : Set X :=
    (N n 0 ∩ ⋂ m, T n m false) ∪
    ⋃ m, N n m ∩ (T n m true ∩ ⋂ k : Fin m, T n k false)
  have ab (n : ℕ) : analytic (bad n) :=
    au (ai (an n 0) (analytic_iInter fun m => atest n m false))
      (analytic_iUnion fun m => ai (an n m) (ai (atest n m true)
        (analytic_iInter fun k => atest n k false)))
  have digit (p : X) (hp : p.1 ∈ codes) (n : ℕ) :
      p ∈ bad n ↔ p.2 n ≠ evaluate b p.1 p.1 n := by
    let H (m : ℕ) := p.1 ∈ decode b (entry p.1 n m)
    have miss (m : ℕ) : p ∈ T n m false ↔ ¬ H m :=
      (not_iff_comm.mp (show H m ↔ p ∉ T n m false from hiff _ (hp n m) p.1).symm).symm
    have hit (m : ℕ) : p ∈ T n m true ↔ H m := Iff.rfl
    simp only [bad, mem_union, mem_inter_iff, mem_iInter, mem_iUnion, miss, hit, N,
      mem_setOf_eq, evaluate]
    by_cases h : ∃ m, H m
    · rw [dite_eq_left h]
      constructor
      · rintro (⟨_,hno⟩ | ⟨m,hn,hm,hl⟩)
        · exact (hno _ (Nat.find_spec h)).elim
        have e : Nat.find h = m := le_antisymm (Nat.find_min' h hm)
          (le_of_not_gt fun lt => hl ⟨_,lt⟩ (Nat.find_spec h))
        rwa [e]
      · exact fun hn => Or.inr ⟨_,hn,Nat.find_spec h,fun k => Nat.find_min h k.isLt⟩
    · rw [dite_eq_right h]
      exact ⟨fun h' => h'.elim And.left (fun ⟨m,_,hm,_⟩ => (h ⟨m,hm⟩).elim),
        fun hn => Or.inl ⟨hn,fun m hm => h ⟨m,hm⟩⟩⟩
  have e : (diagonal b)ᶜ = (Prod.fst ⁻¹' codesᶜ) ∪ ⋃ n, bad n := by
    ext p
    by_cases hp : p.1 ∈ codes
    · simp [diagonal, hp, digit p hp, funext_iff]
    · simp [diagonal, hp]
  change analytic (diagonal b)ᶜ
  rw [e]
  exact au (analytic_preimage measurable_fst validity) (analytic_iUnion ab)

private theorem selector_of_graph {P G : Set X} (hd : dom P = univ)
    (hg : MeasurableSet G) (hu : IsUniformization P G) :
    ∃ f : Baire → Baire, Measurable f ∧ ∀ c, (c, f c) ∈ P := by
  have h (c : Baire) := hu.2 c (by rw [hd]; exact mem_univ _)
  choose f hf using fun c => (h c).exists
  refine ⟨f, ?_, fun c => hu.1 (hf c)⟩
  intro s hs
  have e : f ⁻¹' s = Prod.fst '' (G ∩ Prod.snd ⁻¹' s) := by
    ext c
    constructor
    · exact fun hc => ⟨(c,f c), ⟨hf c,hc⟩, rfl⟩
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      change f x ∈ s
      rw [(h x).unique (hf x) hx]
      exact hy
  rw [e]
  apply (hg.inter (measurable_snd hs)).image_of_measurable_injOn measurable_fst
  rintro ⟨x,y⟩ hy ⟨z,w⟩ hw he
  change x = z at he
  subst z
  exact Prod.ext rfl ((h x).unique hy.1 hw.1)

theorem counterexample :
  ∃ b : ℕ → Set Baire, BasisList b ∧
    ∃ P : Set (Baire × Baire), P = (diagonal b)ᶜ ∧ analytic P ∧
      (∀ c, (sectionAt P c)ᶜ.Subsingleton) ∧ dom P = univ ∧
      (∀ c ∉ codes, sectionAt P c = univ) ∧
      (¬ ∃ f : Baire → Baire, Measurable f ∧ ∀ c, (c, f c) ∈ P) ∧
      ¬ ∃ G, MeasurableSet G ∧ IsUniformization P G := by
  obtain ⟨b,hb⟩ := basis_exists Baire
  let P := (diagonal b)ᶜ
  have hd : dom P = univ := by
    apply eq_univ_of_forall
    intro c
    refine ⟨fun n => evaluate b c c n + 1, ?_⟩
    intro h
    exact Nat.succ_ne_self _ (congrFun h.2 0)
  have hn : ¬ ∃ f : Baire → Baire, Measurable f ∧ ∀ c, (c, f c) ∈ P := by
    rintro ⟨f,hf,hsel⟩
    obtain ⟨c,hc,_,he⟩ := represent b hb f hf
    exact hsel c ⟨hc, congrFun he.symm c⟩
  refine ⟨b,hb,P,rfl,graph b hb,?_,hd,?_,hn,?_⟩
  · intro c y hy z hz
    have hy' : (c,y) ∈ diagonal b := not_not.mp hy
    have hz' : (c,z) ∈ diagonal b := not_not.mp hz
    exact hy'.2.trans hz'.2.symm
  · intro c hc
    exact eq_univ_of_forall fun _ h => hc h.1
  · rintro ⟨G,hg,hu⟩
    exact hn (selector_of_graph hd hg hu)

end PC2D1.FND06.DiagonalSelector
