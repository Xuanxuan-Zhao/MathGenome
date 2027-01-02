import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C01_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Verdicts
import Mathlib.Topology.Connected.TotallyDisconnected

namespace PC2D1.FND06.C01_07
open Ordinal TopologicalSpace Filter Set BorelLevels Verdicts
open scoped Topology
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {ξ : Ordinal.{0}} {f : X → Y}

private theorem first_iff : Baire 1 f ↔ Test 1 f := by
  rw [Baire]
  simp only [lt_irrefl, false_and, or_false, true_and]
  constructor
  · intro h U hu
    obtain ⟨K,hK,e⟩ := h U hu
    exact (additive_iff (Order.lt_succ 1)).mpr ⟨K,fun n =>
      ⟨1,le_rfl,Order.lt_succ _,additive_one.mpr (hK n).isOpen_compl⟩,e⟩
  intro h U hu
  obtain ⟨K,hK,e⟩ := (additive_iff (Order.lt_succ 1)).mp (h U hu)
  refine ⟨K,fun n => ?_,e⟩
  obtain ⟨η,l,r,hm⟩ := hK n
  have eq : η = 1 := le_antisymm (Order.lt_succ_iff.mp r) l
  subst η
  exact isOpen_compl_iff.mp (additive_one.mp hm)

theorem constant : Expected.constant := by
  intro s hs g hg x y
  exact (isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_iff_ordConnected.mpr hs)).constant hg

theorem exampleOnInterval : Expected.exampleOnInterval := by
  intro a b h
  let x : Icc a b := ⟨a,le_rfl,h.le⟩
  let y : Icc a b := ⟨b,h.le,le_rfl⟩
  constructor
  · apply first_iff.mpr
    intro U _
    have hS : IsClosed ({x} : Set (Icc a b)) := isClosed_singleton
    have aux (s : Set (Icc a b)) (hs : IsOpen s ∨ IsClosed s) :
        BorelLevels.Additive (1+1) s := by
      apply (BorelLevels.higher (ξ := 1) le_rfl (Order.lt_succ 1) (s := s) ?_).1
      exact hs.imp additive_one.mpr (fun hc => additive_one.mpr hc.isOpen_compl)
    have e (z : Icc a b) : z.val = a ↔ z = x := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U
    · convert aux univ (.inl isOpen_univ) using 1
      ext z
      simp [endpoint,apply_ite (· ∈ U),h0,h1]
    · convert aux {x}ᶜ (.inl hS.isOpen_compl) using 1
      ext z
      simp [endpoint,apply_ite (· ∈ U),h0,h1,e]
    · convert aux {x} (.inr hS) using 1
      ext z
      simp [endpoint,apply_ite (· ∈ U),h0,h1,e]
    · convert aux ∅ (.inl isOpen_empty) using 1
      ext z
      simp [endpoint,apply_ite (· ∈ U),h0,h1]
  rintro ⟨g,hg,ht⟩
  have eq := tendsto_nhds_unique_of_eventuallyEq (ht x) (ht y)
    (Eventually.of_forall fun n => constant _ ordConnected_Icc _ (hg n) x y)
  simp [endpoint,x,y,h.ne'] at eq

variable [MetrizableSpace X] [MetrizableSpace Y] [SeparableSpace Y]

private theorem limit_test (h : 1 < ξ) (g : ℕ → X → Y)
    (hg : ∀ n, ∃ η, 1 ≤ η ∧ η < ξ ∧ Test η (g n))
    (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) : Test ξ f := by
  classical
  intro U hu
  let := pseudoMetrizableSpaceUniformity Y
  have := pseudoMetrizableSpaceUniformity_countably_generated Y
  obtain ⟨b,hb⟩ := exists_seq_basis Y
  let K (j : ℕ) := if _root_.closure (b j) ⊆ U then _root_.closure (b j) else ∅
  have hc (j) : IsClosed (K j) := by
    unfold K
    split
    · exact isClosed_closure
    · exact isClosed_empty
  have sub (j) : K j ⊆ U := by
    unfold K
    split
    · assumption
    · exact empty_subset _
  let A (j m : ℕ) := ⋂ k : ℕ, g (m+k) ⁻¹' K j
  refine (additive_iff (h.trans (Order.lt_succ ξ))).mpr
    ⟨fun p => A p.unpair.1 p.unpair.2,fun p => ⟨ξ,h.le,Order.lt_succ _,?_⟩,?_⟩
  · apply (BorelLevels.closure (X := X) h.le).2.2.2.1
    intro k
    obtain ⟨η,l,r,t⟩ := hg (p.unpair.2+k)
    have ha := t _ (hc p.unpair.1).isOpen_compl
    rcases (Order.succ_le_iff.mpr r).eq_or_lt with e | e
    · rw [← e]
      exact ha
    · exact additive_raise (l.trans (Order.lt_succ η).le) e ha
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨p,hp⟩
    apply sub p.unpair.1
    apply (hc _).mem_of_tendsto (ht x)
    apply eventually_atTop.2
    refine ⟨p.unpair.2,fun n hn => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact mem_iInter.mp hp k
  intro hx
  obtain ⟨_,⟨j,rfl⟩,hj,hsub⟩ := hb.exists_closure_subset (hu.mem_nhds (show f x ∈ U from hx))
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((ht x).eventually
    (hb.mem_nhds (mem_range_self j) hj : ∀ᶠ z in 𝓝 (f x), z ∈ b j))
  refine ⟨Nat.pair j m,?_⟩
  simp only [Nat.unpair_pair,A,K,ite_eq_left hsub,mem_iInter,mem_preimage]
  exact fun k => subset_closure (hm (m+k) (Nat.le_add_right _ _))

section
omit [TopologicalSpace X] [MetrizableSpace X]
private def bits (V : ℕ → Set X) (n : ℕ) (x : X) : ℕ → Prop :=
  fun i => i < n ∧ x ∈ V i

private theorem finiteDecision {R : Set X → Prop} (V : ℕ → Set X) (n : ℕ)
    (h : ∀ i < n, R (V i)) (P : (ℕ → Prop) → Prop) :
    BooleanClosure R {x | P (bits V n x)} := by
  classical
  induction n generalizing P with
  | zero =>
    have e (x : X) : bits V 0 x = fun _ => False := by funext i; simp [bits]
    by_cases hp : P (fun _ => False)
    · simpa [e,hp] using (BooleanClosure.empty (P := R)).compl
    · simpa [e,hp] using (BooleanClosure.empty (P := R))
  | succ n ih =>
    have h' := fun i (hi : i < n) => h i (Nat.lt_succ_of_lt hi)
    have b := BooleanClosure.atom (P := R) (h n (Nat.lt_succ_self _))
    convert (b.inter (ih h' (fun c => P (fun i => c i ∨ i = n)))).union
      (b.compl.inter (ih h' P)) using 1
    ext x
    by_cases hx : x ∈ V n
    · have e : bits V (n+1) x = fun i => bits V n x i ∨ i = n := by
        funext i
        by_cases hi : i = n
        · simp [bits,hi,hx]
        · simp [bits,le_iff_lt_or_eq,hi]
      simp [hx,e]
    · have e : bits V (n+1) x = bits V n x := by
        funext i
        by_cases hi : i = n
        · simp [bits,hi,hx]
        · simp [bits,le_iff_lt_or_eq,hi]
      simp [hx,e]

/-- Report a point realizing the longest consistent initial segment. -/
private theorem decoder [Nonempty X] (S : ℕ → Set X) (n : ℕ) :
    ∃ d : (ℕ → Prop) → X, ∀ c : ℕ → Prop, ∀ k ≤ n, ∀ x : X,
      (∀ i < k, c i ↔ x ∈ S i) → ∀ i < k, c i ↔ d c ∈ S i := by
  classical
  let Q (c : ℕ → Prop) (k : ℕ) := ∃ x : X, ∀ i < k, c i ↔ x ∈ S i
  have h (c) : Q c (Nat.findGreatest (Q c) n) :=
    Nat.findGreatest_spec (Nat.zero_le n) (show Q c 0 from
      ⟨Classical.arbitrary X,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩)
  unfold Q at h
  choose d hd using h
  exact ⟨d,fun c k hk x hx i hi =>
    hd c i (hi.trans_le (Nat.le_findGreatest (P := Q c) hk ⟨x,hx⟩))⟩

end

private theorem pieces (h : 1 < ξ) (hf : Test ξ f) :
    ∃ S : ℕ → Set X, (∀ i, Ambiguous (ξ+1) (S i)) ∧
      ∀ x : X, ∀ U ∈ 𝓝 (f x), ∃ i, x ∈ S i ∧ S i ⊆ f ⁻¹' U := by
  let := pseudoMetrizableSpaceUniformity Y
  have := pseudoMetrizableSpaceUniformity_countably_generated Y
  obtain ⟨b,hb⟩ := exists_seq_basis Y
  choose A ha ea using fun j => (additive_iff (h.trans (Order.lt_succ ξ))).mp
    (hf (b j) (hb.isOpen (mem_range_self j)))
  refine ⟨fun p => A p.unpair.1 p.unpair.2,fun p => ?_,fun x U hu => ?_⟩
  · obtain ⟨η,l,r,hm⟩ := ha p.unpair.1 p.unpair.2
    exact BorelLevels.higher l r (.inr hm)
  obtain ⟨_,⟨j,rfl⟩,hj,hsub⟩ := hb.exists_closure_subset hu
  obtain ⟨k,hk⟩ := mem_iUnion.mp (show x ∈ ⋃ k, A j k by rw [ea]; exact hj)
  refine ⟨Nat.pair j k,?_⟩
  simp only [Nat.unpair_pair]
  refine ⟨hk,fun z hz => hsub (subset_closure ?_)⟩
  change z ∈ f ⁻¹' b j
  rw [← ea]
  exact mem_iUnion.mpr ⟨k,hz⟩

private theorem approximate_test (h : 1 < ξ) (hc : ξ < ω₁) (hf : Test ξ f) :
    ∃ g : ℕ → X → Y, (∀ n, ∃ η, 1 ≤ η ∧ η < ξ ∧ Test η (g n)) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl he =>
    refine ⟨fun _ => f,fun _ => ⟨1,le_rfl,h,fun U _ => ?_⟩,fun x => isEmptyElim x⟩
    have e : f ⁻¹' U = Set.univ := Set.eq_univ_of_forall fun x => isEmptyElim x
    rw [e]
    exact additive_raise le_rfl (Order.lt_succ 1) (additive_one.mpr isOpen_univ)
  | inr hn =>
    obtain ⟨S,hs,base⟩ := pieces h hf
    choose v hv ev using fun i => Verdicts.approximate h hc (S i) (hs i)
    choose d hd using fun n => decoder S n
    let V (n i : ℕ) := v i n
    let c (n : ℕ) (x : X) := bits (V n) n x
    refine ⟨fun n x => f (d n (c n x)),fun n => ?_,fun x => ?_⟩
    · let F := (Finset.range n).image (V n)
      have hF : ∀ s ∈ F, BooleanClosure (Lower ξ) s := by
        intro s hmem
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hmem
        exact hv i n
      obtain ⟨η,l,r,ha⟩ := Verdicts.simultaneous h hc F hF
      refine ⟨η,l,r,fun U _ => (ha _ ?_).1⟩
      exact finiteDecision (R := (· ∈ F)) (V n) n
        (fun i hi => Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
        (fun z => f (d n z) ∈ U)
    apply tendsto_def.mpr
    intro U hu
    obtain ⟨j,hj,hsub⟩ := base x U hu
    have good : ∀ᶠ n in atTop, ∀ i ∈ Iio (j+1), x ∈ v i n ↔ x ∈ S i :=
      (eventually_all_finite (finite_Iio _)).mpr fun i _ => eventually_atTop.mpr (ev i x)
    filter_upwards [good,eventually_ge_atTop (j+1)] with n hen hn'
    have matchBits (i) (hi : i < j+1) : c n x i ↔ x ∈ S i :=
      (and_iff_right (hi.trans_le hn')).trans (hen i hi)
    exact hsub ((hd n (c n x) (j+1) hn' x matchBits j (Nat.lt_succ_self _)).mp
      ((matchBits j (Nat.lt_succ_self _)).mpr hj))

theorem characterization : Expected.characterization.{u,v} := by
  intro X Y _ _ _ _ _ ξ h hc f
  induction ξ using WellFoundedLT.induction generalizing f with
  | ind ξ ih =>
    rcases h.eq_or_lt with rfl | h
    · exact first_iff
    rw [Baire]
    constructor
    · rintro (⟨e,_⟩ | ⟨_,_,g,hg,ht⟩)
      · exact (h.ne' e).elim
      refine limit_test h g (fun n => ?_) ht
      obtain ⟨η,l,r,t⟩ := hg n
      exact ⟨η,l,r,(ih η r l (r.trans hc) _).mp t⟩
    intro hf
    obtain ⟨g,hg,ht⟩ := approximate_test h hc hf
    refine .inr ⟨h,hc,g,fun n => ?_,ht⟩
    obtain ⟨η,l,r,t⟩ := hg n
    exact ⟨η,l,r,(ih η r l (r.trans hc) _).mpr t⟩

end PC2D1.FND06.C01_07
