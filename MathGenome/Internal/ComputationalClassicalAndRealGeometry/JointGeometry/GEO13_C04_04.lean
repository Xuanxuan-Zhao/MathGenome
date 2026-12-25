import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C04_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_GenericClosure
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C04_04

namespace JointGeometry.GEO13

open Set
open Specs.JointGeometry.GEO13_C04_04
open Specs.JointGeometry.GEO13_Definability (fiber)

open private dAnd dPull dNot dFiniteAll from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dimension_reindex from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C04_03

universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}

private local instance : TopologicalSpace F := Preorder.topology F
private local instance : OrderTopology F := ⟨rfl⟩

theorem generic_closure_dimension : genericClosureDimensionStatement.{u,v,w} :=
  generic_fiber_closure

private theorem dimension_bottom_lt (ho : IsOMinimal E) {n : ℕ} {A : Set (Fin n → F)}
    (hA : A.Nonempty) : ⊥ < intrinsicDimension E A := by
  obtain ⟨d, _, hd⟩ := intrinsic_dimension_attained E ho hA
  rw [show intrinsicDimension E A = (d : WithBot ℕ) from hd]
  exact WithBot.bot_lt_coe d

private theorem dimension_iUnion_lt (ho : IsOMinimal E) {n : ℕ}
    {ι : Type*} [Finite ι] {S : ι → Set (Fin n → F)} {d : WithBot ℕ} (hd : ⊥ < d)
    (hdef : ∀ i, Definable E (S i)) (hlt : ∀ i, intrinsicDimension E (S i) < d) :
    intrinsicDimension E (⋃ i, S i) < d := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [intrinsicDimension_empty, hd]
  · have hDef : ∀ X ∈ range S, Definable E X := by
      rintro _ ⟨i, rfl⟩
      exact hdef i
    have he : intrinsicDimension E (⋃₀ range S) = sSup (intrinsicDimension E '' range S) :=
      intrinsic_dimension_finite_union E ho _ (finite_range S) hDef
    rw [← sUnion_range, he]
    apply (((finite_range S).image (intrinsicDimension E)).csSup_lt_iff
      ((range_nonempty S).image _)).2
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hlt i

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem familyFiber_restrict {m n : ℕ} (A : Set (Fin m ⊕ Fin n → F))
    (T : Set (Fin m → F)) (x : Fin m → F) :
    familyFiber (restrictFamily A T) x =
      @ite _ (x ∈ T) (Classical.propDecidable _) (familyFiber A x) ∅ := by
  classical
  ext y
  change (Sum.elim x y ∈ A ∧ Sum.elim x y ∘ Sum.inl ∈ T) ↔ _
  rw [Sum.elim_comp_inl]
  by_cases hx : x ∈ T
  · simp only [hx, ite_true, and_true]
    rfl
  · simp [hx]

private theorem restricted_family_dimension (ho : IsOMinimal E) {m n k : ℕ}
    {A : Set (Fin m ⊕ Fin n → F)} {T : Set (Fin m → F)}
    (hA : Definable E A) (hT : Definable E T) (hne : T.Nonempty)
    (hf : ∀ x ∈ T, intrinsicDimension E (familyFiber A x) = (k : WithBot ℕ)) :
    intrinsicDimension E (restrictFamily A T) = intrinsicDimension E T + (k : WithBot ℕ) := by
  classical
  have hdef : Definable E (restrictFamily A T) := dAnd hA (dPull hT Sum.inl)
  have hstratum :
      {x | intrinsicDimension E (familyFiber (restrictFamily A T) x) = (k : WithBot ℕ)} = T := by
    ext x
    change intrinsicDimension E (familyFiber (restrictFamily A T) x) = _ ↔ _
    rw [familyFiber_restrict]
    by_cases hx : x ∈ T
    · simp [hx, hf x hx]
    · simp [hx, intrinsicDimension_empty]
  have h := (family_dimension_formula E ho _ hdef).2 k
  dsimp only at h
  rw [hstratum] at h
  rw [← h hne]
  congr 1
  ext z
  change (z ∈ A ∧ z ∘ Sum.inl ∈ T) ↔ ((z ∈ A ∧ z ∘ Sum.inl ∈ T) ∧ z ∘ Sum.inl ∈ T)
  exact ⟨fun hz => ⟨hz, hz.2⟩, And.left⟩

/-- Strict dimension drop on every nonempty fiber of the second family
implies strict dimension drop for its total space. -/
private theorem family_dimension_lt (ho : IsOMinimal E) {m n : ℕ}
    {A B : Set (Fin m ⊕ Fin n → F)} (hA : Definable E A) (hB : Definable E B)
    (hne : A.Nonempty)
    (hlt : ∀ x, (familyFiber B x).Nonempty →
      intrinsicDimension E (familyFiber B x) < intrinsicDimension E (familyFiber A x)) :
    intrinsicDimension E B < intrinsicDimension E A := by
  classical
  let p : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let T (k : Fin (n + 1) × Fin (n + 1)) : Set (Fin m → F) :=
    {x | intrinsicDimension E (familyFiber A x) = (k.1.val : WithBot ℕ) ∧
         intrinsicDimension E (familyFiber B x) = (k.2.val : WithBot ℕ)}
  have hT (k) : Definable E (T k) := dAnd
    ((family_dimension_formula E ho A hA).1 _) ((family_dimension_formula E ho B hB).1 _)
  let S (k) := {z : Fin (m + n) → F | z ∘ p ∈ restrictFamily B (T k)}
  have hS (k) : Definable E (S k) := dPull (dAnd hB (dPull (hT k) Sum.inl)) p
  have hcover : {z : Fin (m + n) → F | z ∘ p ∈ B} = ⋃ k, S k := by
    ext z
    change z ∘ p ∈ B ↔ z ∈ ⋃ k, S k
    rw [mem_iUnion]
    constructor
    · intro hz
      let x := z ∘ p ∘ Sum.inl
      let y := z ∘ p ∘ Sum.inr
      have hxy : Sum.elim x y = z ∘ p := by
        funext i
        cases i <;> rfl
      have hBy : y ∈ familyFiber B x := by
        change Sum.elim x y ∈ B
        rwa [hxy]
      obtain ⟨b, _, hb⟩ := intrinsic_dimension_attained E ho ⟨y, hBy⟩
      have hAx : (familyFiber A x).Nonempty := by
        by_contra hn
        have h := hlt x ⟨y, hBy⟩
        rw [not_nonempty_iff_eq_empty.mp hn, intrinsicDimension_empty] at h
        exact not_lt_bot h
      obtain ⟨a, _, ha⟩ := intrinsic_dimension_attained E ho hAx
      have ha' := intrinsic_dimension_le_ambient E ho (familyFiber A x)
      have hb' := intrinsic_dimension_le_ambient E ho (familyFiber B x)
      rw [ha] at ha'
      rw [hb] at hb'
      exact ⟨(⟨a, Nat.lt_succ_of_le (WithBot.coe_le_coe.mp ha')⟩, ⟨b, Nat.lt_succ_of_le (WithBot.coe_le_coe.mp hb')⟩), hz, ha, hb⟩
    · rintro ⟨k, hz⟩
      exact hz.1
  have hbot : ⊥ < intrinsicDimension E A := by
    rw [← dimension_reindex p hA]
    obtain ⟨a, ha⟩ := hne
    exact dimension_bottom_lt ho ⟨a ∘ p.symm, by simpa [Function.comp_def] using ha⟩
  rw [← dimension_reindex p hB, hcover]
  apply dimension_iUnion_lt ho hbot hS
  intro k
  by_cases hneT : (T k).Nonempty
  · have hdefB : Definable E (restrictFamily B (T k)) := dAnd hB (dPull (hT k) Sum.inl)
    have hdefA : Definable E (restrictFamily A (T k)) := dAnd hA (dPull (hT k) Sum.inl)
    have hBdim := restricted_family_dimension ho hB (hT k) hneT (fun _ hx => hx.2)
    have hAdim := restricted_family_dimension ho hA (hT k) hneT (fun _ hx => hx.1)
    have hle : intrinsicDimension E (restrictFamily A (T k)) ≤ intrinsicDimension E A := by
      rw [← dimension_reindex p hdefA, ← dimension_reindex p hA]
      exact intrinsic_dimension_mono E ho fun _ hx => hx.1
    obtain ⟨t, _, ht⟩ := intrinsic_dimension_attained E ho hneT
    obtain ⟨x, hx⟩ := hneT
    have hBx : (familyFiber B x).Nonempty := by
      by_contra hn
      have h := hx.2
      rw [not_nonempty_iff_eq_empty.mp hn, intrinsicDimension_empty] at h
      exact WithBot.bot_ne_coe h
    have hk := hlt x hBx
    rw [hx.1, hx.2] at hk
    have hkNat : k.2.val < k.1.val := WithBot.coe_lt_coe.mp hk
    change intrinsicDimension E {z | z ∘ p ∈ restrictFamily B (T k)} < _
    rw [dimension_reindex p hdefB, hBdim]
    rw [hAdim] at hle
    apply lt_of_lt_of_le _ hle
    rw [show intrinsicDimension E (T k) = (t : WithBot ℕ) from ht]
    exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_left hkNat t)
  · have he : S k = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hz => hneT ⟨_, hz.2⟩
    rw [he, intrinsicDimension_empty]
    exact hbot


open private dScalarSection from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability

private theorem definable_one_coordinate_fiber {n : ℕ} {A : Set (Fin 1 ⊕ Fin n → F)}
    (hA : Definable E A) (x : Fin 1 → F) :
    Definable E (familyFiber A x) := by
  have hx : (fun _ : Fin 1 => x 0) = x := funext fun j => congrArg x (Fin.eq_zero j).symm
  have h := dScalarSection (dPull hA Sum.swap) (x 0)
  rw [hx] at h
  convert h using 1
  ext y
  change Sum.elim x y ∈ A ↔ Sum.elim y x ∘ Sum.swap ∈ A
  rw [show Sum.elim y x ∘ Sum.swap = Sum.elim x y from funext fun i => by cases i <;> rfl]

private theorem finite_of_dimension_lt_one (ho : IsOMinimal E) {S : Set (Fin 1 → F)}
    (hS : Definable E S) (hlt : intrinsicDimension E S < (1 : WithBot ℕ)) : S.Finite := by
  by_cases hne : S.Nonempty
  · obtain ⟨d, _, hd⟩ := intrinsic_dimension_attained E ho hne
    have hzero : d = 0 := by
      have h : (d : WithBot ℕ) < (1 : WithBot ℕ) := hd ▸ hlt
      exact Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp h)
    exact ((intrinsic_dimension_zero_iff E ho hS).mp (by simpa [hzero] using hd)).1
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact finite_empty

private def coordinateSplit {n : ℕ} (i : Fin (n + 1)) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
  (Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique (Fin 1) PUnit.{1})).trans
      ((Equiv.optionEquivSumPUnit _).symm.trans (finSuccEquiv' i).symm))

@[simp] private theorem coordinateSplit_inl {n : ℕ} (i : Fin (n + 1)) (j : Fin 1) :
    coordinateSplit i (Sum.inl j) = i := rfl

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem precompose_closure {ι κ : Type*} (p : ι ≃ κ) (A : Set (ι → F)) :
    {z : κ → F | z ∘ p ∈ closure A} = closure {z : κ → F | z ∘ p ∈ A} :=
  (Homeomorph.piCongrLeft (Y := fun _ => F) p).symm.preimage_closure A

/-- The points added by taking closure in the slices perpendicular to one
coordinate have smaller dimension. Every other newly added point has its
coordinate in the finite exceptional set for fiber closure. -/
private theorem coordinate_frontier (ho : IsOMinimal E) {n : ℕ}
    {A : Set (Fin (n + 1) → F)} (hA : Definable E A) (hne : A.Nonempty)
    (ih : ∀ {C : Set (Fin n → F)}, Definable E C → C.Nonempty →
      intrinsicDimension E (closure C \ C) < intrinsicDimension E C)
    (i : Fin (n + 1)) :
    ∃ B : Set (Fin (n + 1) → F), Definable E B ∧ intrinsicDimension E B < intrinsicDimension E A ∧
      ∃ K : Set F, K.Finite ∧ ∀ z ∈ closure A \ A, z ∉ B → z i ∈ K := by
  let p := coordinateSplit i
  let A' := {z : Fin 1 ⊕ Fin n → F | z ∘ p.symm ∈ A}
  let B' := {z : Fin 1 ⊕ Fin n → F | z ∘ Sum.inr ∈ closure (fiber A' (z ∘ Sum.inl))} \ A'
  have hA' : Definable E A' := dPull hA p.symm
  have hB' : Definable E B' := dAnd (definable_closure_family E hA') (dNot hA')
  refine ⟨{z | z ∘ p ∈ B'}, dPull hB' p, ?_, ?_⟩
  · rw [dimension_reindex p hB', ← dimension_reindex p.symm hA]
    apply family_dimension_lt ho hA' hB'
    · obtain ⟨a, ha⟩ := hne
      exact ⟨a ∘ p, by simpa [A', Function.comp_def] using ha⟩
    · intro x hx
      have he : familyFiber B' x = closure (familyFiber A' x) \ familyFiber A' x := by
        ext y
        change (y ∈ closure (fiber A' (Sum.elim x y ∘ Sum.inl)) ∧ Sum.elim x y ∉ A') ↔ _
        rw [Sum.elim_comp_inl]
        rfl
      rw [he] at hx ⊢
      have hneFiber : (familyFiber A' x).Nonempty := by
        by_contra hn
        rw [not_nonempty_iff_eq_empty.mp hn, closure_empty, empty_sdiff] at hx
        exact hx.ne_empty rfl
      exact ih (definable_one_coordinate_fiber hA' x) hneFiber
  · let X := {x | closure (fiber A' x) ≠ fiber (closure A') x}
    obtain ⟨hX, hltX⟩ := generic_fiber_closure E ho hA'
    refine ⟨(fun x : Fin 1 → F => x 0) '' X, (finite_of_dimension_lt_one ho hX hltX).image _, ?_⟩
    intro z hz hzB
    let x := (z ∘ p) ∘ Sum.inl
    let y := (z ∘ p) ∘ Sum.inr
    have hxy : Sum.elim x y = z ∘ p := by
      funext j
      cases j <;> rfl
    have hz' : z ∘ p ∈ closure A' := by
      have h := hz.1
      change z ∘ p ∈ _
      rw [← precompose_closure p.symm A]
      simpa [Function.comp_def] using h
    have hnz' : z ∘ p ∉ A' := by
      simpa [A', Function.comp_def] using hz.2
    refine ⟨x, ?_, by simp [x, p, Function.comp_def]⟩
    intro he
    apply hzB
    refine ⟨?_, hnz'⟩
    change y ∈ closure (fiber A' x)
    rw [he]
    change Sum.elim x y ∈ closure A'
    rwa [hxy]

private theorem strict_frontier_dimension (ho : IsOMinimal E) {n : ℕ}
    {A : Set (Fin n → F)} (hA : Definable E A) (hne : A.Nonempty) :
    intrinsicDimension E (closure A \ A) < intrinsicDimension E A := by
  classical
  induction n with
  | zero =>
    have hfin : A.Finite := Set.toFinite _
    rw [hfin.isClosed.closure_eq, sdiff_self, intrinsicDimension_empty]
    exact dimension_bottom_lt ho hne
  | succ n ih =>
    by_cases hzero : intrinsicDimension E A = 0
    · have hfin := ((intrinsic_dimension_zero_iff E ho hA).mp hzero).1
      rw [hfin.isClosed.closure_eq, sdiff_self, intrinsicDimension_empty]
      exact dimension_bottom_lt ho hne
    · have hpos : (0 : WithBot ℕ) < intrinsicDimension E A := by
        obtain ⟨a, _, ha⟩ := intrinsic_dimension_attained E ho hne
        rw [show intrinsicDimension E A = (a : WithBot ℕ) from ha] at hzero ⊢
        exact lt_of_le_of_ne (WithBot.coe_le_coe.mpr (Nat.zero_le a)) (Ne.symm hzero)
      choose B hB hBdim K hK hcover using coordinate_frontier ho hA hne (fun hC => ih hC)
      let R := (closure A \ A) \ ⋃ i, B i
      have hR : Definable E R := dAnd (dAnd (definable_closure hA) (dNot hA))
        (dNot (definable_finite_boolean E B hB).2)
      have hRf : R.Finite := (Set.Finite.pi' hK).subset fun z hz i =>
        hcover i z hz.1 (fun hzi => hz.2 (mem_iUnion.mpr ⟨i, hzi⟩))
      have hRdim : intrinsicDimension E R < intrinsicDimension E A := by
        by_cases hr : R.Nonempty
        · have he : intrinsicDimension E R = 0 :=
            (intrinsic_dimension_zero_iff E ho hR).mpr ⟨hRf, hr⟩
          rw [he]
          exact hpos
        · rw [not_nonempty_iff_eq_empty.mp hr, intrinsicDimension_empty]
          exact dimension_bottom_lt ho hne
      let S : Option (Fin (n + 1)) → Set (Fin (n + 1) → F) := fun j => j.elim R B
      refine (intrinsic_dimension_mono E ho (Y := ⋃ j, S j) ?_).trans_lt
        (dimension_iUnion_lt ho (dimension_bottom_lt ho hne) ?_ ?_)
      · intro z hz
        by_cases hz' : z ∈ ⋃ i, B i
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hz'
          exact mem_iUnion.mpr ⟨some i, hi⟩
        · exact mem_iUnion.mpr ⟨none, hz, hz'⟩
      · intro j
        cases j with
        | none => exact hR
        | some i => exact hB i
      · intro j
        cases j with
        | none => exact hRdim
        | some i => exact hBdim i

theorem closure_dimension : closureDimensionStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n A hA hne
  have hlt := strict_frontier_dimension ho hA hne
  refine ⟨hlt, le_antisymm ?_ (intrinsic_dimension_mono E ho subset_closure)⟩
  let S : Set (Set (Fin n → F)) := {A, closure A \ A}
  have hdef : ∀ X ∈ S, Definable E X := by
    intro X hX
    rcases mem_insert_iff.mp hX with rfl | hX
    · exact hA
    · rw [mem_singleton_iff.mp hX]
      exact dAnd (definable_closure hA) (dNot hA)
  have hS : ⋃₀ S = closure A := by
    rw [sUnion_pair, union_sdiff_self, union_eq_self_of_subset_left subset_closure]
  have he : intrinsicDimension E (⋃₀ S) = sSup (intrinsicDimension E '' S) :=
    intrinsic_dimension_finite_union E ho S ((finite_singleton _).insert _) hdef
  change intrinsicDimension E (closure A) ≤ intrinsicDimension E A
  rw [← hS, he]
  apply csSup_le'
  rintro _ ⟨X, hX, rfl⟩
  rcases mem_insert_iff.mp hX with rfl | hX
  · exact le_rfl
  · rw [mem_singleton_iff.mp hX]
    exact hlt.le

end JointGeometry.GEO13
