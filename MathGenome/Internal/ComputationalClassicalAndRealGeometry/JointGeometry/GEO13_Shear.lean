import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C04_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Shear
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Nat.WithBot

namespace JointGeometry.GEO13

open Set Function Polynomial
open Specs.JointGeometry.GEO13_Shear
open private dAnd dCongr dPull dNot dLt dImp dEx
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dExistsScalar from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Choice
open private dForall infinite_has_interval from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MonotoneInterval
open private dimension_reindex dimension_equiv definable_coordinate_map from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C04_03
open private admits_power le_dimension_of_admits from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_DimensionRules
open private ScalarDefinable scalar_const scalar_coord scalar_add scalar_mul
  definable_restrict_map continuous_snoc from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry

universe u v w
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}
local instance : E.language.Structure F := E.interpretation
private local instance : TopologicalSpace F := Preorder.topology F
private local instance : OrderTopology F := ⟨rfl⟩

private abbrev Pred {ι : Type} (E : Expansion F) (P : (ι → F) → Prop) :=
  Definable E {x | P x}

private theorem scalar_pow' {ι : Type} {f : (ι → F) → F}
    (hf : ScalarDefinable E f) (k : ℕ) : ScalarDefinable E (fun x => f x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (scalar_const (E := E) (ι := ι) 1)
  | succ k ih => simpa only [pow_succ] using scalar_mul ih hf

private theorem scalar_sum' {ι κ : Type} (s : Finset κ) {f : κ → (ι → F) → F}
    (hf : ∀ i ∈ s, ScalarDefinable E (f i)) :
    ScalarDefinable E (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (scalar_const (E := E) (ι := ι) 0)
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      scalar_add (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private noncomputable def coeffPolynomial {m : ℕ} (c : Fin (m + 1) → F) : Polynomial F :=
  ∑ i : Fin (m + 1), monomial i (c i)

omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem coeffPolynomial_degree {m : ℕ} (c : Fin (m + 1) → F) :
    (coeffPolynomial c).natDegree ≤ m :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem coeffPolynomial_injective {m : ℕ} :
    Injective (coeffPolynomial (F := F) (m := m)) := by
  classical
  have hc (c : Fin (m + 1) → F) (i : Fin (m + 1)) :
      (coeffPolynomial c).coeff i = c i := by
    simp only [coeffPolynomial, finsetSum_coeff, coeff_monomial, Fin.val_inj]
    simp
  intro c d h
  funext i
  rw [← hc c i, h, hc]

private theorem scalar_coeff_eval {ι : Type} {m : ℕ} {f : Fin (m + 1) → (ι → F) → F}
    {t : (ι → F) → F} (hf : ∀ i, ScalarDefinable E (f i)) (ht : ScalarDefinable E t) :
    ScalarDefinable E (fun x => (coeffPolynomial (fun i => f i x)).eval (t x)) := by
  simpa only [coeffPolynomial, eval_finsetSum, eval_monomial] using
    scalar_sum' Finset.univ (fun i _ => scalar_mul (hf i) (scalar_pow' ht i))

private theorem scalar_polynomial_eval {ι : Type} (p : Polynomial F)
    {t : (ι → F) → F} (ht : ScalarDefinable E t) :
    ScalarDefinable E (fun x => p.eval (t x)) := by
  simpa only [eval_eq_sum, Polynomial.sum] using
    scalar_sum' p.support (fun i _ => scalar_mul (scalar_const (p.coeff i)) (scalar_pow' ht i))

private theorem definable_substitute {ι κ : Type} [Finite κ] {A : Set (κ → F)}
    (hA : Definable E A) {f : (ι → F) → κ → F}
    (hf : ∀ j, ScalarDefinable E (fun x => f x j)) :
    Pred E (fun x => f x ∈ A) := by
  exact Set.Definable.preimage_map hf hA

private theorem definable_fixed_familyFiber {m n : ℕ} {A : Set ((Fin m ⊕ Fin n) → F)}
    (hA : Definable E A) (x : Fin m → F) : Definable E (familyFiber A x) :=
  definable_substitute hA (fun j => by
    cases j with
    | inl i => exact scalar_const (x i)
    | inr i => exact scalar_coord i)

private theorem dimension_dim_mono (ho : IsOMinimal E) {ι : Type} [Fintype ι]
    {X Y : Set (ι → F)} (hX : Definable E X) (hY : Definable E Y) (h : X ⊆ Y) :
    intrinsicDimension E X ≤ intrinsicDimension E Y := by
  let p := Fintype.equivFin ι
  rw [← dimension_reindex p hX, ← dimension_reindex p hY]
  exact intrinsic_dimension_mono E ho (fun _ hx => h hx)

/-- Combine the fiber formula over the finitely many nonempty dimension strata. -/
private theorem dimension_total_le (ho : IsOMinimal E) {m n : ℕ}
    (A : Set ((Fin m ⊕ Fin n) → F)) (hA : Definable E A) {b k : ℕ}
    (hb : ∀ d : ℕ, intrinsicDimension E {x | intrinsicDimension E (familyFiber A x) =
      (d : WithBot ℕ)} ≤ (b : WithBot ℕ))
    (hk : ∀ x, intrinsicDimension E (familyFiber A x) ≤ (k : WithBot ℕ)) :
    intrinsicDimension E A ≤ (↑(b + k) : WithBot ℕ) := by
  let S (d : Fin (k + 1)) := {x | intrinsicDimension E (familyFiber A x) =
    (↑(d : ℕ) : WithBot ℕ)}
  let p : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let X (d : Fin (k + 1)) := {z : Fin (m + n) → F | z ∘ p ∈ restrictFamily A (S d)}
  obtain ⟨hd, hf⟩ := family_dimension_formula E ho A hA
  have hR (d) : Definable E (restrictFamily A (S d)) :=
    dAnd hA (dPull (hd _) Sum.inl)
  have hX (d) : Definable E (X d) := dPull (hR d) p
  have hu : {z : Fin (m + n) → F | z ∘ p ∈ A} = ⋃ d, X d := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hz
      let x := z ∘ p ∘ Sum.inl
      have hy : (z ∘ p ∘ Sum.inr) ∈ familyFiber A x := by
        change Sum.elim x (z ∘ p ∘ Sum.inr) ∈ A
        convert hz using 1
        funext i
        cases i <;> rfl
      obtain ⟨d, _, he⟩ := intrinsic_dimension_attained E ho ⟨_, hy⟩
      have hdk : d ≤ k := WithBot.coe_le_coe.mp (he.ge.trans (hk x))
      exact ⟨⟨d, Nat.lt_succ_of_le hdk⟩, hz, he⟩
    · rintro ⟨d, hz, _⟩
      exact hz
  rw [← dimension_reindex p hA, hu, ← sUnion_range]
  change Specs.JointGeometry.GEO13_Dimension.intrinsicDimension E (⋃₀ range X) ≤ _
  rw [intrinsic_dimension_finite_union E ho _ (finite_range X) (by rintro _ ⟨d,rfl⟩; exact hX d)]
  apply csSup_le'
  rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
  change intrinsicDimension E {z | z ∘ p ∈ restrictFamily A (S d)} ≤ _
  rw [dimension_reindex p (hR d)]
  by_cases hne : (S d).Nonempty
  · rw [show intrinsicDimension E (restrictFamily A (S d)) =
      intrinsicDimension E (S d) + (↑(d : ℕ) : WithBot ℕ) from hf d hne]
    change _ ≤ (b : WithBot ℕ) + (k : WithBot ℕ)
    exact add_le_add (hb d) (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ d.isLt))
  · have he : restrictFamily A (S d) = ∅ := by
      rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact eq_empty_iff_forall_notMem.mpr (fun z hz => hz.2)
    rw [he, intrinsicDimension_empty]
    exact bot_le

private theorem dim_le_zero_of_finite (ho : IsOMinimal E) {n : ℕ}
    {A : Set (Fin n → F)} (hA : Definable E A) (hf : A.Finite) :
    intrinsicDimension E A ≤ (0 : WithBot ℕ) := by
  by_cases hne : A.Nonempty
  · exact (intrinsic_dimension_zero_iff E ho hA).2 ⟨hf, hne⟩ |>.le
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, intrinsicDimension_empty]
    exact bot_le

private theorem finite_of_dim_le_zero (ho : IsOMinimal E) {n : ℕ}
    {A : Set (Fin n → F)} (hA : Definable E A) (hd : intrinsicDimension E A ≤ (0 : WithBot ℕ)) :
    A.Finite := by
  by_cases hne : A.Nonempty
  · obtain ⟨d, _, he⟩ := intrinsic_dimension_attained E ho hne
    have h : d = 0 := Nat.eq_zero_of_le_zero (WithBot.coe_le_coe.mp (he.ge.trans hd))
    exact ((intrinsic_dimension_zero_iff E ho hA).1 (by simpa [h] using he)).1
  · exact (Set.not_nonempty_iff_eq_empty.mp hne).symm ▸ finite_empty


private def snocFiber {n : ℕ} (A : Set (Fin (n + 1) → F)) (x : Fin n → F) :
    Set F := {t | Fin.snoc x t ∈ A}

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem fin_one_eq (x : Fin 1 → F) : (fun _ => x 0) = x :=
  funext fun i => congrArg x (Subsingleton.elim 0 i)

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem scalar_finite_iff {s : Set F} :
    {x : Fin 1 → F | x 0 ∈ s}.Finite ↔ s.Finite := by
  constructor
  · intro h
    exact finite_of_finite_preimage h (fun t _ => ⟨fun _ => t, rfl⟩)
  · intro h
    exact h.preimage (fun x _ y _ hxy => by rw [← fin_one_eq x, ← fin_one_eq y, hxy])

private theorem dim_one_of_infinite (ho : IsOMinimal E)
    {X : Set (Fin 1 → F)} (hX : Definable E X) (hi : X.Infinite) :
    intrinsicDimension E X = (↑(1 : ℕ) : WithBot ℕ) := by
  obtain ⟨d, _, he⟩ := intrinsic_dimension_attained E ho hi.nonempty
  have hle : d ≤ 1 := WithBot.coe_le_coe.mp (he.ge.trans (intrinsic_dimension_le_ambient E ho X))
  have hd : d = 1 := by
    by_contra hn
    have hd0 : d = 0 := by omega
    exact hi (finite_of_dim_le_zero ho hX (by change Specs.JointGeometry.GEO13_Dimension.intrinsicDimension E X ≤ _; rw [he, hd0]; exact le_rfl))
  simpa only [hd] using he

private theorem dim_one_iff_infinite (ho : IsOMinimal E)
    {X : Set (Fin 1 → F)} (hX : Definable E X) :
    intrinsicDimension E X = (↑(1 : ℕ) : WithBot ℕ) ↔ X.Infinite := by
  refine ⟨fun hd hf => ?_, dim_one_of_infinite ho hX⟩
  have h := dim_le_zero_of_finite ho hX hf
  rw [hd, ← WithBot.coe_zero] at h
  have := WithBot.coe_le_coe.mp h
  omega

private theorem definable_snoc_infinite (ho : IsOMinimal E) {n : ℕ}
    {A : Set (Fin (n + 1) → F)} (hA : Definable E A) :
    let B := {x | (snocFiber A x).Infinite}
    Definable E B ∧
      (B.Nonempty → intrinsicDimension E B + (↑(1 : ℕ) : WithBot ℕ) ≤
        intrinsicDimension E A) := by
  let p : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let R := {z : (Fin n ⊕ Fin 1) → F | z ∘ p.symm ∈ A}
  have hR : Definable E R := dPull hA p.symm
  have he (x : Fin n → F) :
      familyFiber R x = {y : Fin 1 → F | y 0 ∈ snocFiber A x} := by
    ext y
    change Sum.elim x y ∘ p.symm ∈ A ↔ Fin.snoc x (y 0) ∈ A
    suffices Sum.elim x y ∘ p.symm = Fin.snoc x (y 0) by rw [this]
    apply (Equiv.arrowCongr p (Equiv.refl F)).symm.injective
    change (Sum.elim x y ∘ p.symm) ∘ p = Fin.snoc x (y 0) ∘ p
    funext i
    cases i with
    | inl i => simp [p, finSumFinEquiv_apply_left, show Fin.castAdd 1 i = i.castSucc from rfl]
    | inr i =>
      have : i = 0 := Subsingleton.elim _ _
      subst i
      simp [p, finSumFinEquiv_apply_right, show Fin.natAdd n (0 : Fin 1) = Fin.last n from rfl]
  obtain ⟨hd, hf⟩ := family_dimension_formula E ho R hR
  have hB : {x | (snocFiber A x).Infinite} =
      {x | intrinsicDimension E (familyFiber R x) = (↑(1 : ℕ) : WithBot ℕ)} := by
    ext x
    simpa only [mem_ofPred_eq, he, Set.Infinite, scalar_finite_iff] using
      (dim_one_iff_infinite ho (definable_fixed_familyFiber hR x)).symm
  dsimp only
  rw [hB]
  refine ⟨hd _, fun hn => ?_⟩
  rw [← hf 1 hn]
  have h₁ : Definable E (restrictFamily R
      {x | intrinsicDimension E (familyFiber R x) = (↑(1 : ℕ) : WithBot ℕ)}) :=
    dAnd hR (dPull (hd _) Sum.inl)
  have h₂ := dimension_dim_mono ho h₁ hR inter_subset_left
  have h₃ : intrinsicDimension E R = intrinsicDimension E A :=
    dimension_reindex p.symm hA
  exact h₂.trans_eq h₃

private theorem definable_family_snoc_infinite (ho : IsOMinimal E) {m n : ℕ}
    {W : Set ((Fin m ⊕ Fin (n + 1)) → F)} (hW : Definable E W) :
    Definable E {z : (Fin m ⊕ Fin n) → F |
      (snocFiber (familyFiber W (z ∘ Sum.inl)) (z ∘ Sum.inr)).Infinite} := by
  let p : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let R : Set (Fin (m + n + 1) → F) :=
    {z | Sum.elim (z ∘ Fin.castAdd (n + 1)) (z ∘ Fin.natAdd m) ∈ W}
  have hR : Definable E R := by
    apply dCongr (dPull hW (Sum.elim (Fin.castAdd (n + 1)) (Fin.natAdd m)))
    intro z
    suffices Sum.elim (z ∘ Fin.castAdd (n + 1)) (z ∘ Fin.natAdd m) =
        z ∘ Sum.elim (Fin.castAdd (n + 1)) (Fin.natAdd m) by
      change _ ∈ W ↔ _ ∈ W
      rw [this]
    funext i
    cases i <;> rfl
  apply dCongr (dPull (definable_snoc_infinite ho hR).1 p.symm)
  intro z
  suffices snocFiber (familyFiber W (z ∘ Sum.inl)) (z ∘ Sum.inr) =
      snocFiber R (z ∘ p.symm) by rw [this]
  ext t
  change Sum.elim (z ∘ Sum.inl) (Fin.snoc (z ∘ Sum.inr) t) ∈ W ↔
    Sum.elim (Fin.snoc (α := fun _ : Fin (m + n + 1) => F) (z ∘ p.symm) t ∘ Fin.castAdd (n + 1))
      (Fin.snoc (α := fun _ : Fin (m + n + 1) => F) (z ∘ p.symm) t ∘ Fin.natAdd m) ∈ W
  suffices Sum.elim (z ∘ Sum.inl) (Fin.snoc (z ∘ Sum.inr) t) =
      Sum.elim (Fin.snoc (α := fun _ : Fin (m + n + 1) => F) (z ∘ p.symm) t ∘ Fin.castAdd (n + 1))
        (Fin.snoc (α := fun _ : Fin (m + n + 1) => F) (z ∘ p.symm) t ∘ Fin.natAdd m) by rw [this]
  funext i
  cases i with
  | inl i =>
    change z (.inl i) = Fin.snoc (α := fun _ : Fin (m + n + 1) => F) (z ∘ p.symm) t (Fin.castAdd (n + 1) i)
    rw [← Fin.castSucc_castAdd, Fin.snoc_castSucc]
    simp [p, finSumFinEquiv_symm_apply_castAdd]
  | inr i =>
    change Fin.snoc (α := fun _ : Fin (n + 1) => F) (z ∘ Sum.inr) t i = Fin.snoc (α := fun _ : Fin (m + n + 1) => F) (z ∘ p.symm) t (Fin.natAdd m i)
    change Fin.snoc (α := fun _ : Fin (n + 1) => F) (z ∘ Sum.inr) t i = (Fin.snoc (α := fun _ : Fin (m + n + 1) => F) (z ∘ p.symm) t ∘ Fin.natAdd m) i
    rw [Fin.snoc_comp_natAdd]
    congr 1
    funext k
    simp [p, finSumFinEquiv_symm_apply_natAdd]


private theorem finite_snoc_bad_of_dim_lt_two (ho : IsOMinimal E)
    {A : Set (Fin 2 → F)} (hA : Definable E A)
    (hdim : intrinsicDimension E A < (↑(2 : ℕ) : WithBot ℕ)) :
    {x : Fin 1 → F | (snocFiber A x).Infinite}.Finite := by
  obtain ⟨hB, hdimB⟩ := definable_snoc_infinite ho hA
  apply finite_of_dim_le_zero ho hB
  by_cases hn : {x : Fin 1 → F | (snocFiber A x).Infinite}.Nonempty
  · obtain ⟨d, _, he⟩ := intrinsic_dimension_attained E ho hn
    have hh := (hdimB hn).trans_lt hdim
    change Specs.JointGeometry.GEO13_Dimension.intrinsicDimension E
      {x : Fin 1 → F | (snocFiber A x).Infinite} + _ < _ at hh
    rw [he] at hh
    change (↑(d + 1) : WithBot ℕ) < (↑(2 : ℕ) : WithBot ℕ) at hh
    have hd : d = 0 := by
      have hnat : d + 1 < 2 := WithBot.coe_lt_coe.mp hh
      omega
    exact he.le.trans (by simp [hd])
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, intrinsicDimension_empty]
    exact bot_le

private def locallyHolds (P : F → Prop) (t : F) : Prop :=
  ∃ a b, t ∈ Ioo a b ∧ ∀ r ∈ Ioo a b, P r

private theorem definable_locallyHolds {ι : Type} {P : (ι → F) → F → Prop}
    (hP : Pred E (fun z : ι ⊕ Fin 1 → F => P (z ∘ Sum.inl) (z (.inr 0))))
    (j : ι) : Pred E (fun x => locallyHolds (P x) (x j)) := by
  apply dExistsScalar
  apply dExistsScalar
  apply dAnd (dAnd (dLt (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl j)))
    (dLt (Sum.inl (Sum.inl j)) (Sum.inr 0)))
  apply dForall
  exact dImp
    (dAnd (dLt (Sum.inl (Sum.inl (Sum.inr 0))) (Sum.inr 0))
      (dLt (Sum.inr 0) (Sum.inl (Sum.inr 0))))
    (dPull hP (Sum.map (Sum.inl ∘ Sum.inl) id))

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem locallyHolds_open (P : F → Prop) : IsOpen {t | locallyHolds P t} := by
  apply isOpen_iff_mem_nhds.2
  rintro t ⟨a, b, ht, hP⟩
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun r hr => ⟨a,b,hr,hP⟩)

omit [IsRealClosed F] in
/-- A finite subfamily of polynomials that hit locally can be evaluated at a
common nearby point outside the roots of all pairwise differences. -/
private theorem locallyHolds_finite_coefficients {m : ℕ} (A : Set (Fin 2 → F))
    (N : ℕ) (hfin : ∀ x, (snocFiber A x).Finite)
    (hN : ∀ x, (snocFiber A x).ncard ≤ N) (t : F) :
    {c : Fin (m + 1) → F | locallyHolds
      (fun r => Fin.snoc (fun _ => r) ((coeffPolynomial c).eval r) ∈ A) t}.Finite := by
  classical
  by_contra hi
  obtain ⟨C, hC, hcard⟩ := (show Set.Infinite _ from hi).exists_subset_card_eq (N + 1)
  let T := ⋂ c : C, {r | locallyHolds
    (fun s => Fin.snoc (fun _ => s) ((coeffPolynomial c.val).eval s) ∈ A) r}
  have hT : IsOpen T := isOpen_iInter_of_finite (fun c => locallyHolds_open _)
  have ht : t ∈ T := mem_iInter.2 (fun c => hC c.property)
  let R := ⋃ c ∈ C, ⋃ d ∈ C, {r | c ≠ d ∧ (coeffPolynomial c).eval r = (coeffPolynomial d).eval r}
  have hR : R.Finite := by
    apply C.finite_toSet.biUnion
    intro c hc
    apply C.finite_toSet.biUnion
    intro d hd
    by_cases he : c = d
    · simp [he]
    · have hp : coeffPolynomial c - coeffPolynomial d ≠ 0 :=
        sub_ne_zero.mpr (fun heq => he (coeffPolynomial_injective heq))
      exact (finite_setOfPred_isRoot hp).subset (fun r hr => by
        change (coeffPolynomial c - coeffPolynomial d).eval r = 0
        exact by rw [eval_sub, (show c ≠ d ∧ _ from hr).2, sub_self])
  have hTi : T.Infinite := by
    obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hT.mem_nhds ht)
    exact (Set.Ioo_infinite (hab.1.trans hab.2)).mono hsub
  obtain ⟨r, hr, hrR⟩ := hTi.exists_notMem_finite hR
  let f (c : Fin (m + 1) → F) := (coeffPolynomial c).eval r
  have hinj : InjOn f C := by
    intro c hc d hd he
    by_contra hne
    exact hrR (mem_iUnion.2 ⟨c, mem_iUnion.2 ⟨hc,
      mem_iUnion.2 ⟨d, mem_iUnion.2 ⟨hd, hne, he⟩⟩⟩⟩)
  have hsub : f '' C ⊆ snocFiber A (fun _ => r) := by
    rintro _ ⟨c,hc,rfl⟩
    obtain ⟨a,b,hrab,hab⟩ := mem_iInter.mp hr ⟨c,hc⟩
    exact hab r hrab
  have hn := (ncard_le_ncard hsub (hfin _)).trans (hN _)
  rw [hinj.ncard_image, ncard_coe_finset, hcard] at hn
  omega


private theorem polynomial_hits_definable {ι : Type} {m : ℕ}
    {A : Set ((Fin m ⊕ Fin 2) → F)} (hA : Definable E A)
    (s : Fin m → ι) (c : Fin (m + 1) → ι) (t : ι) :
    Pred E (fun z => Fin.snoc (fun _ => z t) ((coeffPolynomial (z ∘ c)).eval (z t))
      ∈ familyFiber A (z ∘ s)) := by
  apply definable_substitute hA
  intro j
  cases j with
  | inl i => exact scalar_coord (s i)
  | inr i =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa only [Sum.elim_inr, Fin.snoc_last, Function.comp_def] using
        scalar_coeff_eval (E := E) (fun k => scalar_coord (c k)) (scalar_coord t)
    · simpa only [Sum.elim_inr, Fin.snoc_castSucc] using (scalar_coord (E := E) t)

/-- The local incidence relation has finite fibers over the line. Over any
bad coefficient tuple its fiber contains an interval. -/
private theorem finite_bad_polynomials (ho : IsOMinimal E) {m : ℕ}
    {A : Set (Fin 2 → F)} (hA : Definable E A)
    (hfin : ∀ x, (snocFiber A x).Finite) :
    {c : Fin (m + 1) → F | ∃ t, locallyHolds
      (fun r => Fin.snoc (fun _ => r) ((coeffPolynomial c).eval r) ∈ A) t}.Finite := by
  let P (c : Fin (m + 1) → F) (r : F) :=
    Fin.snoc (fun _ => r) ((coeffPolynomial c).eval r) ∈ A
  let B := {c | ∃ t, locallyHolds (P c) t}
  let L : Set ((Fin (m + 1) ⊕ Fin 1) → F) :=
    {z | locallyHolds (P (z ∘ Sum.inl)) (z (.inr 0))}
  let L' : Set ((Fin 1 ⊕ Fin (m + 1)) → F) := {z | z ∘ Sum.swap ∈ L}
  have hL : Definable E L := by
    apply definable_locallyHolds
    apply definable_substitute hA
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [Fin.snoc_last, Function.comp_def] using scalar_coeff_eval (E := E)
        (fun k => scalar_coord (Sum.inl (Sum.inl k))) (scalar_coord (Sum.inr 0))
    · simpa only [Fin.snoc_castSucc] using
        (scalar_coord (E := E) (Sum.inr 0 : (Fin (m + 1) ⊕ Fin 1) ⊕ Fin 1))
  have hL' : Definable E L' := dPull hL Sum.swap
  obtain ⟨N, hN⟩ := uniform_finiteness E ho 1 A hA hfin
  have hdimL' : intrinsicDimension E L' ≤ (↑(1 : ℕ) : WithBot ℕ) := by
    apply dimension_total_le ho L' hL' (b := 1) (k := 0)
    · intro d
      exact intrinsic_dimension_le_ambient E ho _
    · intro t
      apply dim_le_zero_of_finite ho (definable_fixed_familyFiber hL' t)
      have he : familyFiber L' t = {c | locallyHolds (P c) (t 0)} := by ext c; rfl
      rw [he]
      exact locallyHolds_finite_coefficients A N hfin hN (t 0)
  have hdimL : intrinsicDimension E L ≤ (↑(1 : ℕ) : WithBot ℕ) :=
    (dimension_reindex (Equiv.sumComm _ _) hL).ge.trans hdimL'
  obtain ⟨hd, hf⟩ := family_dimension_formula E ho L hL
  have heB : B = {c | intrinsicDimension E (familyFiber L c) = (↑(1 : ℕ) : WithBot ℕ)} := by
    ext c
    change (∃ t, locallyHolds (P c) t) ↔ intrinsicDimension E (familyFiber L c) = _
    rw [show intrinsicDimension E (familyFiber L c) = (↑(1 : ℕ) : WithBot ℕ) ↔
      (familyFiber L c).Infinite from dim_one_iff_infinite ho (definable_fixed_familyFiber hL c)]
    have he : familyFiber L c = {y | locallyHolds (P c) (y 0)} := by ext z; rfl
    rw [he]
    change (∃ t, locallyHolds (P c) t) ↔ ¬ {y : Fin 1 → F | y 0 ∈
      {t | locallyHolds (P c) t}}.Finite
    rw [scalar_finite_iff]
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
        ((locallyHolds_open (P c)).mem_nhds ht)
      exact (Set.Ioo_infinite (hab.1.trans hab.2)).mono hsub
    · intro h
      exact (show Set.Infinite _ from h).nonempty
  change B.Finite
  rw [heB]
  apply finite_of_dim_le_zero ho (hd _)
  by_cases hn : B.Nonempty
  · obtain ⟨d, _, he⟩ := intrinsic_dimension_attained E ho hn
    let S := {c | intrinsicDimension E (familyFiber L c) = (↑(1 : ℕ) : WithBot ℕ)}
    have hR : Definable E (restrictFamily L S) := dAnd hL (dPull (hd _) Sum.inl)
    have hle := (dimension_dim_mono ho hR hL inter_subset_left).trans hdimL
    have hnS : S.Nonempty := by simpa only [S, ← heB] using hn
    have hfS : intrinsicDimension E (restrictFamily L S) =
        intrinsicDimension E S + (↑(1 : ℕ) : WithBot ℕ) := hf 1 hnS
    have heS : intrinsicDimension E S = (d : WithBot ℕ) := by
      simpa only [S, ← heB] using he
    rw [hfS, heS] at hle
    have hnat : d + 1 ≤ 1 := WithBot.coe_le_coe.mp hle
    have hd0 : d = 0 := by omega
    exact heS.le.trans (by simp [hd0])
  · rw [← heB, Set.not_nonempty_iff_eq_empty.mp hn, intrinsicDimension_empty]
    exact bot_le

private theorem planar_polynomial_finite (ho : IsOMinimal E) {m : ℕ}
    {W : Set ((Fin m ⊕ Fin 2) → F)} (hW : Definable E W)
    (hbad : ∀ s, {x | (snocFiber (familyFiber W s) x).Infinite}.Finite) :
    ∃ p : Polynomial F, p.natDegree ≤ m ∧
      ∀ s, {t | Fin.snoc (fun _ => t) (p.eval t) ∈ familyFiber W s}.Finite := by
  classical
  have hInf := definable_family_snoc_infinite ho hW
  let W₀ : Set ((Fin m ⊕ Fin 2) → F) := {z | z ∈ W ∧
    ¬ (snocFiber (familyFiber W (z ∘ Sum.inl)) (z ∘ Sum.inr ∘ Fin.castSucc)).Infinite}
  have hW₀ : Definable E W₀ := dAnd hW (dNot (dPull hInf (Sum.map id Fin.castSucc)))
  have hfin (s : Fin m → F) (x : Fin 1 → F) : (snocFiber (familyFiber W₀ s) x).Finite := by
    by_cases h : (snocFiber (familyFiber W s) x).Finite
    · exact h.subset (fun _ hz => hz.1)
    · apply finite_empty.subset
      intro t ht
      apply ht.2
      change (snocFiber (familyFiber W (Sum.elim s (Fin.snoc x t) ∘ Sum.inl))
        (Sum.elim s (Fin.snoc x t) ∘ Sum.inr ∘ Fin.castSucc)).Infinite
      rwa [Sum.elim_comp_inl, ← Function.comp_assoc, Sum.elim_comp_inr, Fin.snoc_comp_castSucc]
  let Bad : Set ((Fin m ⊕ Fin (m + 1)) → F) := {z | ∃ t, locallyHolds
    (fun r => Fin.snoc (fun _ => r) ((coeffPolynomial (z ∘ Sum.inr)).eval r) ∈
      familyFiber W₀ (z ∘ Sum.inl)) t}
  have hBad : Definable E Bad := by
    apply dExistsScalar
    apply definable_locallyHolds
    exact polynomial_hits_definable hW₀ (Sum.inl ∘ Sum.inl ∘ Sum.inl)
      (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Sum.inr 0)
  have hdim : intrinsicDimension E Bad ≤ (m : WithBot ℕ) := by
    apply dimension_total_le ho Bad hBad (b := m) (k := 0)
    · intro d
      exact intrinsic_dimension_le_ambient E ho _
    · intro s
      apply dim_le_zero_of_finite ho (definable_fixed_familyFiber hBad s)
      exact finite_bad_polynomials ho (definable_fixed_familyFiber hW₀ s) (hfin s)
  let p : Fin m ⊕ Fin (m + 1) ≃ Fin (m + (m + 1)) := finSumFinEquiv
  let Bad' := {z : Fin (m + (m + 1)) → F | z ∘ p ∈ Bad}
  let f (z : Bad') := z.val ∘ p ∘ Sum.inr
  have hf : DefinableMap E f := definable_coordinate_map (p ∘ Sum.inr) (dPull hBad p)
  have hrange : intrinsicDimension E (range f) ≤ (m : WithBot ℕ) := calc
    _ ≤ intrinsicDimension E Bad' := intrinsic_dimension_image E ho f hf
    _ = intrinsicDimension E Bad := dimension_reindex p hBad
    _ ≤ _ := hdim
  have hproper : range f ≠ univ := by
    intro he
    rw [he] at hrange
    have hfull := le_dimension_of_admits ho (admits_power E (m + 1))
    have hn : m + 1 ≤ m := WithBot.coe_le_coe.mp (hfull.trans hrange)
    omega
  obtain ⟨c,hc⟩ := (ne_univ_iff_exists_notMem _).mp hproper
  refine ⟨coeffPolynomial c, coeffPolynomial_degree c, fun s => ?_⟩
  let T := {t | Fin.snoc (fun _ => t) ((coeffPolynomial c).eval t) ∈ familyFiber W₀ s}
  have hT : Definable₁ E T := by
    apply definable_substitute (definable_fixed_familyFiber hW₀ s)
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [Fin.snoc_last] using
        scalar_polynomial_eval (E := E) (coeffPolynomial c) (scalar_coord (0 : Fin 1))
    · simpa only [Fin.snoc_castSucc] using (scalar_coord (E := E) (0 : Fin 1))
  have hTf : T.Finite := by
    by_contra hi
    obtain ⟨a,b,hab,hsub⟩ := infinite_has_interval ho hT hi
    obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hab
    apply hc
    let z := Sum.elim s c
    have hz : z ∈ Bad := ⟨t,a,b,ht,fun _ hr => hsub hr⟩
    refine ⟨⟨z ∘ p.symm, ?_⟩, ?_⟩
    · change (z ∘ p.symm) ∘ p ∈ Bad
      convert hz using 1
      funext i
      simp
    · funext i
      simp [f, z]
  have hExc : {t : F | (snocFiber (familyFiber W s) (fun _ => t)).Infinite}.Finite := by
    have hh : {x : Fin 1 → F | (snocFiber (familyFiber W s) (fun _ => x 0)).Infinite}.Finite :=
      (hbad s).subset (by
        intro x hx
        change (snocFiber (familyFiber W s) (fun _ => x 0)).Infinite at hx
        rwa [fin_one_eq] at hx)
    exact scalar_finite_iff.1 hh
  apply (hTf.union hExc).subset
  intro t ht
  by_cases he : (snocFiber (familyFiber W s) (fun _ => t)).Infinite
  · exact Or.inr he
  · refine Or.inl ⟨ht, ?_⟩
    change ¬ (snocFiber (familyFiber W (Sum.elim s _ ∘ Sum.inl))
      (Sum.elim s (Fin.snoc (fun _ : Fin 1 => t) ((coeffPolynomial c).eval t)) ∘
        Sum.inr ∘ Fin.castSucc)).Infinite
    rwa [Sum.elim_comp_inl, ← Function.comp_assoc, Sum.elim_comp_inr, Fin.snoc_comp_castSucc]

/-- A single bounded-degree graph meets every fiber in finitely many points. -/
theorem polynomial_curve_finite_intersections : polynomialCurveStatement.{u,v,w} := by
  intro F _ _ _ _ E ho m q
  induction q with
  | zero =>
    intro W hW hd
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun s => ?_⟩
    have hfin := finite_of_dim_le_zero ho (definable_fixed_familyFiber hW s) (by
      obtain h := hd s
      exact Nat.WithBot.lt_one_iff_le_zero.mp h)
    apply (hfin.image (fun x => x 0)).subset
    intro t ht
    refine ⟨_, ht, ?_⟩
    exact Fin.cons_zero _ _
  | succ q ih =>
    intro W hW hd
    let B : Set ((Fin m ⊕ Fin (q + 1)) → F) :=
      {z | (snocFiber (familyFiber W (z ∘ Sum.inl)) (z ∘ Sum.inr)).Infinite}
    have hB : Definable E B := definable_family_snoc_infinite ho hW
    have heB (s : Fin m → F) :
        familyFiber B s = {x | (snocFiber (familyFiber W s) x).Infinite} := by
      ext x
      rfl
    have hdB (s : Fin m → F) :
        intrinsicDimension E (familyFiber B s) < (↑(q + 1) : WithBot ℕ) := by
      rw [heB]
      obtain ⟨_, hle⟩ := definable_snoc_infinite ho (definable_fixed_familyFiber hW s)
      by_cases hne : {x | (snocFiber (familyFiber W s) x).Infinite}.Nonempty
      · obtain ⟨d, _, he⟩ := intrinsic_dimension_attained E ho hne
        have hh := (hle hne).trans_lt (hd s)
        change Specs.JointGeometry.GEO13_Dimension.intrinsicDimension E
          {x | (snocFiber (familyFiber W s) x).Infinite} + _ < _ at hh
        rw [he] at hh
        have hh' : d + 1 < q + 1 + 1 := WithBot.coe_lt_coe.mp hh
        have hlt : d < q + 1 := by omega
        exact he.trans_lt (WithBot.coe_lt_coe.mpr hlt)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, intrinsicDimension_empty]
        exact WithBot.bot_lt_coe _
    obtain ⟨p, hp, hpf⟩ := ih B hB hdB
    let g (t : F) : Fin (q + 1) → F := Fin.cons t (fun i => (p i).eval t)
    let M : Set ((Fin m ⊕ Fin 2) → F) := {z |
      Fin.snoc (g (z (.inr 0))) (z (.inr (Fin.last 1))) ∈ familyFiber W (z ∘ Sum.inl)}
    have hM : Definable E M := by
      apply definable_substitute hW
      intro j
      cases j with
      | inl i => exact scalar_coord (Sum.inl i)
      | inr i =>
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa only [Sum.elim_inr, Fin.snoc_last] using
            (scalar_coord (E := E) (Sum.inr (Fin.last 1) : Fin m ⊕ Fin 2))
        · simp only [Sum.elim_inr, Fin.snoc_castSucc]
          refine Fin.cases ?_ (fun k => ?_) i
          · exact scalar_coord (Sum.inr 0)
          · exact scalar_polynomial_eval (p k) (scalar_coord (Sum.inr 0))
    have hfM (s : Fin m → F) (x : Fin 1 → F) :
        snocFiber (familyFiber M s) x = snocFiber (familyFiber W s) (g (x 0)) := by
      ext r
      change Fin.snoc (g ((Fin.snoc x r : Fin 2 → F) 0))
        ((Fin.snoc x r : Fin 2 → F) (Fin.last 1)) ∈ familyFiber W s ↔
          Fin.snoc (g (x 0)) r ∈ familyFiber W s
      rw [Fin.snoc_apply_zero, Fin.snoc_last]
    have hbad (s : Fin m → F) :
        {x | (snocFiber (familyFiber M s) x).Infinite}.Finite := by
      have h : {t | (snocFiber (familyFiber W s) (g t)).Infinite}.Finite := by
        simpa only [g, heB, mem_ofPred_eq] using hpf s
      have hh := scalar_finite_iff.2 h
      exact hh.subset (fun x hx => by simpa only [mem_ofPred_eq, hfM] using hx)
    obtain ⟨r, hr, hrf⟩ := planar_polynomial_finite ho hM hbad
    refine ⟨Fin.snoc p r, ?_, fun s => (hrf s).subset ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hr
      · simpa only [Fin.snoc_castSucc] using hp j
    · intro t ht
      have he : (fun i => ((Fin.snoc (α := fun _ : Fin (q + 1) => Polynomial F) p r) i).eval t) =
          Fin.snoc (fun i => (p i).eval t) (r.eval t) := by
        funext i
        exact Fin.lastCases (by simp) (fun j => by simp) i
      change Fin.cons t
        (fun i => ((Fin.snoc (α := fun _ : Fin (q + 1) => Polynomial F) p r) i).eval t) ∈
          familyFiber W s at ht
      rw [he, Fin.cons_snoc_eq_snoc_cons] at ht
      change r.eval t ∈ snocFiber (familyFiber M s) (fun _ => t)
      rw [hfM]
      exact ht

private def shearTranslate {n : ℕ} (s : Fin n → F) :
    (Fin (n + 1) → F) ≃ (Fin (n + 1) → F) where
  toFun x := Fin.snoc (fun i => s i + x i.succ) (x 0)
  invFun x := Fin.cons (x (Fin.last n)) (fun i => x i.castSucc - s i)
  left_inv x := by
    funext i
    exact Fin.cases (by simp) (fun j => by simp) i
  right_inv x := by
    funext i
    exact Fin.lastCases (by simp) (fun j => by simp) i

private noncomputable def shearHomeomorph {n : ℕ} (p : Fin n → Polynomial F) :
    (Fin (n + 1) → F) ≃ₜ (Fin (n + 1) → F) where
  toFun x := Fin.snoc (fun i => x i.castSucc - (p i).eval (x (Fin.last n))) (x (Fin.last n))
  invFun x := Fin.snoc (fun i => x i.castSucc + (p i).eval (x (Fin.last n))) (x (Fin.last n))
  left_inv x := by
    funext i
    exact Fin.lastCases (by simp) (fun j => by simp) i
  right_inv x := by
    funext i
    exact Fin.lastCases (by simp) (fun j => by simp) i
  continuous_toFun :=
    continuous_snoc (continuous_pi fun i => (continuous_apply i.castSucc).sub
      ((p i).continuous.comp (continuous_apply (Fin.last n)))) (continuous_apply (Fin.last n))
  continuous_invFun :=
    continuous_snoc (continuous_pi fun i => (continuous_apply i.castSucc).add
      ((p i).continuous.comp (continuous_apply (Fin.last n)))) (continuous_apply (Fin.last n))

/-- Apply the curve theorem to first-coordinate translates and subtract the curve. -/
theorem polynomial_shear_finite_fibers : polynomialShearStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n A hA hd
  let W : Set ((Fin n ⊕ Fin (n + 1)) → F) :=
    {z | shearTranslate (z ∘ Sum.inl) (z ∘ Sum.inr) ∈ A}
  have hW : Definable E W := by
    apply definable_substitute hA
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [shearTranslate, Equiv.coe_fn_mk, Fin.snoc_last, Function.comp_def] using
        (scalar_coord (E := E) (Sum.inr 0 : Fin n ⊕ Fin (n + 1)))
    · simpa only [shearTranslate, Equiv.coe_fn_mk, Fin.snoc_castSucc, Function.comp_def] using
        scalar_add (scalar_coord (E := E) (Sum.inl j : Fin n ⊕ Fin (n + 1)))
          (scalar_coord (Sum.inr j.succ))
  have hdW (s : Fin n → F) : intrinsicDimension E (familyFiber W s) < (↑(n + 1) : WithBot ℕ) := by
    let e : familyFiber W s ≃ A := (shearTranslate s).subtypeEquiv (fun _ => Iff.rfl)
    have he : DefinableMap E (fun x => (e x).val) := by
      change DefinableMap E (fun x : familyFiber W s => shearTranslate s x.val)
      apply definable_restrict_map (definable_fixed_familyFiber hW s)
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [shearTranslate, Equiv.coe_fn_mk, Fin.snoc_last, Function.comp_def] using
          (scalar_coord (E := E) (0 : Fin (n + 1)))
      · simpa only [shearTranslate, Equiv.coe_fn_mk, Fin.snoc_castSucc, Function.comp_def] using
          scalar_add (scalar_const (E := E) (s j)) (scalar_coord j.succ)
    exact (dimension_equiv e he).trans_lt hd
  obtain ⟨p,hp,hpf⟩ := polynomial_curve_finite_intersections E ho W hW hdW
  refine ⟨p, shearHomeomorph p, hp, ?_, ?_, fun z => (hpf z).subset ?_⟩
  · intro u t
    simp [shearHomeomorph]
  · intro z t
    simp [shearHomeomorph]
  · intro t ht
    have he : (shearHomeomorph p).symm (Fin.snoc z t) =
        shearTranslate z (Fin.cons t (fun i => (p i).eval t)) := by
      simp [shearHomeomorph, shearTranslate]
    change shearTranslate z (Fin.cons t (fun i => (p i).eval t)) ∈ A
    rw [← he]
    obtain ⟨x, hx, hxe⟩ := ht
    rw [← hxe, Homeomorph.symm_apply_apply]
    exact hx

end JointGeometry.GEO13
