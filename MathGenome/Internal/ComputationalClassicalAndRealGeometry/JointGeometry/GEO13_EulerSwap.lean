import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerIntegral
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EulerSwap
import Mathlib.GroupTheory.Perm.Sign
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13

open Set
open scoped BigOperators
open Specs.JointGeometry.GEO13_EulerSwap
open Specs.JointGeometry.GEO13_EulerIntegral (eulerIndicator cutBand)
set_option linter.style.haveILetI false
open private indicator_hasLevels fiber_definableLevels unaryIntegral_const
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerIntegral
open private dAnd dCongr dEx dPull from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability

universe u v w
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}

private theorem levels_reindex {m n : ℕ} {f : (Fin m → F) → ℤ}
    (hf : HasDefinableLevels E f) (r : Fin m → Fin n) :
    HasDefinableLevels E (fun z => f (z ∘ r)) := by
  letI := E.interpretation
  exact ⟨hf.1.subset (range_comp_subset_range _ _), fun k =>
    Set.Definable.preimage_comp r (hf.2 k)⟩

private theorem levels_const {n : ℕ} (a : ℤ) :
    HasDefinableLevels E (fun _ : Fin n → F => a) := by
  letI := E.interpretation
  refine ⟨(finite_singleton a).subset (by rintro _ ⟨x, rfl⟩; simp), fun k => ?_⟩
  rcases eq_or_ne a k with rfl | h
  · rw [preimage_const_of_mem (mem_singleton _)]
    exact Set.definable_univ
  · rw [preimage_const_of_notMem (show a ∉ ({k} : Set ℤ) from h)]
    exact Set.definable_empty

private theorem levels_linear {n : ℕ} {f g : (Fin n → F) → ℤ}
    (hf : HasDefinableLevels E f) (hg : HasDefinableLevels E g) (a b : ℤ) :
    HasDefinableLevels E (fun x => a * f x + b * g x) := by
  letI := E.interpretation
  classical
  refine ⟨((hf.1.prod hg.1).image (fun p : ℤ × ℤ => a * p.1 + b * p.2)).subset ?_, fun k => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨(f x, g x), ⟨mem_range_self _, mem_range_self _⟩, rfl⟩
  · let I := (hf.1.toFinset ×ˢ hg.1.toFinset).filter
      (fun p : ℤ × ℤ => a * p.1 + b * p.2 = k)
    have he : (fun x => a * f x + b * g x) ⁻¹' {k} =
        ⋃ p : I, (f ⁻¹' {p.val.1}) ∩ (g ⁻¹' {p.val.2}) := by
      ext x
      constructor
      · intro hx
        exact mem_iUnion.mpr ⟨⟨(f x, g x), by simpa [I] using hx⟩, by simp⟩
      · intro hx
        obtain ⟨p, hp, hq⟩ := mem_iUnion.mp hx
        have hp' : f x = p.val.1 := hp
        have hq' : g x = p.val.2 := hq
        change a * f x + b * g x = k
        rw [hp', hq']
        exact (Finset.mem_filter.mp p.property).2
    rw [he]
    exact Set.definable_iUnion_of_finite fun p => (hf.2 p.val.1).inter (hg.2 p.val.2)

omit [IsRealClosed F] in
private theorem eulerIntegral_zero {n : ℕ} :
    Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral (F := F) n (fun _ => 0) = 0 := by
  simpa [Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic, eulerIndicator] using
    (eulerCharacteristic_empty (F := F) (n := n))

private theorem integral_sum {ι : Type*} {n : ℕ} (ho : IsOMinimal E)
    (I : Finset ι) (f : ι → (Fin n → F) → ℤ) (hf : ∀ i ∈ I, HasDefinableLevels E (f i)) :
    HasDefinableLevels E (fun x => ∑ i ∈ I, f i x) ∧
      Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral n (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral n (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      And.intro (levels_const (F := F) (E := E) (n := n) 0) eulerIntegral_zero
  | insert j I hj ih =>
    have hj' := hf j (Finset.mem_insert_self ..)
    obtain ⟨hI, hsum⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert hj]
    constructor
    · simpa only [one_mul] using levels_linear hj' hI 1 1
    · rw [← hsum]
      simpa only [one_mul] using eulerIntegral_linear ho hj' hI 1 1

theorem eulerIntegralLevels : eulerIntegralLevelsStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho n f hf
  have h k := indicator_hasLevels (hf.2 k)
  have hscaled (k : ℤ) : HasDefinableLevels E
      (fun x => k * eulerIndicator (f ⁻¹' {k}) x) := by
    simpa only [zero_mul, add_zero] using levels_linear (h k) (h k) k 0
  have he : (fun x => ∑ k ∈ hf.1.toFinset, k * eulerIndicator (f ⁻¹' {k}) x) = f := by
    funext x
    rw [Finset.sum_eq_single (f x)]
    · simp [eulerIndicator]
    · intro k _ hk
      simp [eulerIndicator, Ne.symm hk]
    · exact fun hm => (hm (hf.1.mem_toFinset.mpr (mem_range_self _))).elim
  have hs := (integral_sum ho hf.1.toFinset _ (fun k _ => hscaled k)).2
  rw [he] at hs
  change Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral n f = _
  rw [hs]
  apply Finset.sum_congr rfl
  intro k _
  simpa only [zero_mul, add_zero, Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic] using eulerIntegral_linear ho (h k) (h k) k 0

/-- Integrating a terminal block produces a finite-valued definable function of the prefix. -/
theorem eulerFiberIntegral : eulerFiberIntegralStatement.{u,v,w} := by
  intro F _ _ _ _ E ho m n
  induction n with
  | zero =>
    intro f hf
    have he (x : Fin m → F) : Fin.append x Fin.elim0 = x := by
      ext j
      exact Fin.append_left x Fin.elim0 j
    change HasDefinableLevels E (fun x => f (Fin.append x Fin.elim0)) ∧
      Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral m f = Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral m (fun x => f (Fin.append x Fin.elim0))
    simpa only [he] using And.intro hf (rfl : Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral m f = Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral m f)
  | succ n ih =>
    intro f hf
    let p := fun z : Fin (m + n) → F => Specs.JointGeometry.GEO13_EulerIntegral.unaryEulerIntegral (fun t => f (Fin.snoc z t))
    have hp : HasDefinableLevels E p := lastIntegralLevels E ho f hf
    have he (x : Fin m → F) :
        Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral (n + 1) (fun y => f (Fin.append x y)) =
          Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral n (fun y => p (Fin.append x y)) := by
      simp only [Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral, p, Fin.append_snoc]
    change HasDefinableLevels E (fun x => Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral (n + 1) (fun y => f (Fin.append x y))) ∧
      Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral (m + n) p =
        Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral m (fun x => Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral (n + 1) (fun y => f (Fin.append x y)))
    simpa only [he] using ih p hp


private theorem definable_appendFiber {m n : ℕ} {s : Set (Fin (m + n) → F)}
    (hs : Definable E s) (x : Fin m → F) :
    Definable E {y : Fin n → F | Fin.append x y ∈ s} := by
  letI := E.interpretation
  have h := dPull (P := fun z => z ∈ s) hs
    (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin m) (Fin n)))
  have hparam (i : Fin m) :
      Definable E {z : (Fin n ⊕ Fin m) → F | z (Sum.inr i) = x i} :=
    dPull (P := fun z : Fin 1 → F => z 0 = x i)
      (Set.Definable.singleton_of_mem E.language (mem_univ (x i))) (fun _ => Sum.inr i)
  have hparams : Definable E {z : (Fin n ⊕ Fin m) → F | ∀ i, z (Sum.inr i) = x i} := by
    have he : {z : (Fin n ⊕ Fin m) → F | ∀ i, z (Sum.inr i) = x i} =
        ⋂ i, {z | z (Sum.inr i) = x i} := by ext; simp
    rw [he]
    exact Set.definable_iInter_of_finite hparam
  refine dCongr (dEx (h.inter hparams)) fun y => ?_
  have he (v : Fin m → F) :
      Sum.elim y v ∘ (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin m) (Fin n))) =
        Fin.append v y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [Function.comp_def]
    · simp [Function.comp_def]
  change _ ↔ (∃ v : Fin m → F, (Sum.elim y v ∘ _) ∈ s ∧ (∀ i, v i = x i))
  simp only [he]
  exact ⟨fun hy => ⟨x, hy, fun _ => rfl⟩, fun ⟨v, hv, hvx⟩ => funext hvx ▸ hv⟩

private theorem append_fiber_levels {m n : ℕ} {f : (Fin (m + n) → F) → ℤ}
    (hf : HasDefinableLevels E f) (x : Fin m → F) :
    HasDefinableLevels E (fun y => f (Fin.append x y)) :=
  ⟨hf.1.subset (range_comp_subset_range _ _), fun k => definable_appendFiber (hf.2 k) x⟩

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem snoc_pair {n : ℕ} (z : Fin n → F) (a b : F) :
    Fin.snoc (α := fun _ => F) (Fin.snoc z a) b = Fin.append z ![a, b] := by
  have h : (![a, b] : Fin 2 → F) = Fin.snoc (α := fun _ => F) (![a] : Fin 1 → F) b := by
    ext i
    fin_cases i <;> rfl
  rw [h, Fin.append_snoc]
  have h' : (![a] : Fin 1 → F) = Fin.snoc (α := fun _ => F) Fin.elim0 a := by
    ext i
    fin_cases i
    rfl
  rw [h', Fin.append_snoc]
  have ha : Fin.append z (Fin.elim0 : Fin 0 → F) = z := by
    funext i
    exact Fin.append_left z Fin.elim0 i
  rw [ha]

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem snoc_swap_castSucc {n : ℕ} (z : Fin n → F) (a : F) (i j : Fin n) :
    Fin.snoc (α := fun _ => F) z a ∘ Equiv.swap i.castSucc j.castSucc =
      Fin.snoc (α := fun _ => F) (z ∘ Equiv.swap i j) a := by
  classical
  funext k
  refine Fin.lastCases ?_ (fun t => ?_) k
  · simp [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i).symm
      (Fin.castSucc_ne_last j).symm]
  · simp [← (Fin.castSucc_injective _).map_swap]

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem snoc_swap_last {n : ℕ} (z : Fin n → F) (a b : F) :
    Fin.snoc (α := fun _ => F) (Fin.snoc z a) b ∘
      Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) =
    Fin.snoc (α := fun _ => F) (Fin.snoc z b) a := by
  classical
  funext k
  refine Fin.lastCases ?_ (fun t => ?_) k
  · simp
  · refine Fin.lastCases ?_ (fun i => ?_) t
    · simp
    · have hi : i.castSucc.castSucc ≠ (Fin.last n).castSucc :=
        fun h => Fin.castSucc_ne_last i ((Fin.castSucc_injective _) h)
      simp [Equiv.swap_apply_of_ne_of_ne hi (Fin.castSucc_ne_last i.castSucc)]

/-- Remove the last coordinate until the adjacent transposition acts on the final pair. -/
private theorem integral_adjacent (planar : planarEulerInterchangeStatement.{u,v,w})
    (ho : IsOMinimal E) {n : ℕ} (f : (Fin (n + 1) → F) → ℤ)
    (hf : HasDefinableLevels E f) (i : Fin n) :
    Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral (n + 1) (fun z => f (z ∘ Equiv.swap i.castSucc i.succ)) =
      Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral (n + 1) f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.succ_last, Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral]
      congr 1
      funext z
      simp only [snoc_swap_last]
      simp only [snoc_pair]
      exact (planar E ho _ (append_fiber_levels (m := n) (n := 2) hf z)).symm
    · have he : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      simp only [he, Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral, snoc_swap_castSucc]
      exact ih _ (lastIntegralLevels E ho f hf) j

private theorem permutation_of_planar (planar : planarEulerInterchangeStatement.{u,v,w}) :
    eulerPermutationStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n
  cases n with
  | zero =>
    intro f _ σ
    have hs : σ = 1 := Subsingleton.elim _ _
    simp [hs]
  | succ n =>
    let P : Submonoid (Equiv.Perm (Fin (n + 1))) :=
      { carrier := {σ | ∀ f : (Fin (n + 1) → F) → ℤ, HasDefinableLevels E f →
          Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral (n + 1) (fun z => f (z ∘ σ)) = Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral (n + 1) f}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb f hf
          change Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral _ (fun z => f ((z ∘ a) ∘ b)) = _
          exact (ha _ (levels_reindex hf b)).trans (hb _ hf) }
    have hP : P = ⊤ := by
      apply top_unique
      rw [← Equiv.Perm.mclosure_swap_castSucc_succ n, Submonoid.closure_le]
      rintro _ ⟨i, rfl⟩ f hf
      exact integral_adjacent planar ho f hf i
    intro f hf σ
    have hs : σ ∈ P := hP.symm ▸ Submonoid.mem_top σ
    exact hs f hf


private theorem integral_reindex {m n : ℕ} (perm : eulerPermutationStatement.{u,v,w})
    (ho : IsOMinimal E) (h : m = n) (σ : Fin m ≃ Fin n)
    (f : (Fin m → F) → ℤ) (hf : HasDefinableLevels E f) :
    Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral n (fun z => f (z ∘ σ)) = Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral m f := by
  subst n
  exact perm E ho f hf σ

omit [IsRealClosed F] in
private theorem eulerCharacteristic_singleton {n : ℕ} (x : Fin n → F) :
    Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic ({x} : Set (Fin n → F)) = 1 := by
  induction n with
  | zero =>
    change eulerIndicator {x} Fin.elim0 = _
    rw [Subsingleton.elim x Fin.elim0]
    simp [eulerIndicator]
  | succ n ih =>
    change Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral n (fun y => Specs.JointGeometry.GEO13_EulerIntegral.unaryEulerIntegral
      (fun t => eulerIndicator {x} (Fin.snoc y t))) = _
    have he (y : Fin n → F) :
        Specs.JointGeometry.GEO13_EulerIntegral.unaryEulerIntegral (fun t => eulerIndicator {x} (Fin.snoc y t)) =
          eulerIndicator {Fin.init x} y := by
      classical
      have hw (t : F) : Fin.snoc y t = x ↔ y = Fin.init x ∧ t = x (Fin.last n) := by
        nth_rw 1 [← Fin.snoc_init_self x]
        exact Fin.snoc_inj
      by_cases hy : y = Fin.init x
      · rw [show (fun t => eulerIndicator {x} (Fin.snoc y t)) =
            eulerIndicator {x (Fin.last n)} by
              funext t
              have ht : Fin.snoc y t = x ↔ t = x (Fin.last n) := (hw t).trans (by simp [hy])
              simp only [eulerIndicator, Set.indicator, mem_singleton_iff, ht]]
        simpa [eulerIndicator, hy] using unaryEulerIntegral_singleton (x (Fin.last n))
      · rw [show (fun t => eulerIndicator {x} (Fin.snoc y t)) = fun _ => 0 by
            ext t; simp [eulerIndicator, hw, hy]]
        simp [eulerIndicator, hy, unaryIntegral_const]
    simp only [he]
    exact ih (Fin.init x)

private def mapGraph {m n : ℕ} {s : Set (Fin m → F)} (f : s → (Fin n → F)) :
    Set (Fin (m + n) → F) :=
  {z | ∃ x : s, z = Fin.append x.val (f x)}

private theorem mapGraph_definable {m n : ℕ} {s : Set (Fin m → F)} {f : s → (Fin n → F)}
    (hf : DefinableMap E f) : Definable E (mapGraph f) := by
  letI := E.interpretation
  refine dCongr (Set.Definable.preimage_comp finSumFinEquiv hf) fun z => ?_
  change (∃ x : s, z = Fin.append x.val (f x)) ↔
    (∃ x : s, (fun i => z (i.castAdd n)) = x.val ∧ (fun j => z (j.natAdd m)) = f x)
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, funext (Fin.append_left _ _), funext (Fin.append_right _ _)⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, by rw [← hx, ← hy, Fin.append_castAdd_natAdd]⟩

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem mem_mapGraph_append {m n : ℕ} {s : Set (Fin m → F)}
    (f : s → (Fin n → F)) (x : Fin m → F) (y : Fin n → F) :
    Fin.append x y ∈ mapGraph f ↔ ∃ h : x ∈ s, f ⟨x, h⟩ = y := by
  change (∃ a : s, Fin.append x y = Fin.append a.val (f a)) ↔ _
  constructor
  · rintro ⟨a, ha⟩
    have hx : x = a.val := funext fun i => by
      simpa only [Fin.append_left] using congrFun ha (i.castAdd n)
    have hy : y = f a := funext fun j => by
      simpa only [Fin.append_right] using congrFun ha (j.natAdd m)
    subst x
    exact ⟨a.property, hy.symm⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem mapGraph_integral {m n : ℕ} (ho : IsOMinimal E)
    {s : Set (Fin m → F)} {f : s → (Fin n → F)} (hf : DefinableMap E f) :
    Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic (mapGraph f) = Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic s := by
  have h := (eulerFiberIntegral E ho _ (indicator_hasLevels (mapGraph_definable hf))).2
  change Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral (m + n)
      (eulerIndicator (mapGraph f)) = Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral m (fun x => eulerIndicator s x)
  rw [h]
  congr 1
  funext x
  classical
  by_cases hx : x ∈ s
  · have he : (fun y => eulerIndicator (mapGraph f) (Fin.append x y)) =
        eulerIndicator {f ⟨x, hx⟩} := by
      funext y
      simp only [eulerIndicator, Set.indicator, mem_mapGraph_append, hx, mem_singleton_iff]
      simp [eq_comm]
    rw [he]
    change Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic {f ⟨x, hx⟩} = eulerIndicator s x
    rw [eulerCharacteristic_singleton]
    simp [eulerIndicator, hx]
  · have he : (fun y => eulerIndicator (mapGraph f) (Fin.append x y)) =
        fun _ => 0 := by
      funext y
      simp only [eulerIndicator, Set.indicator, mem_mapGraph_append, hx, IsEmpty.exists_iff, ite_false]
    rw [he]
    change Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral n (fun _ => 0) = eulerIndicator s x
    rw [eulerIntegral_zero]
    simp [eulerIndicator, hx]

/-- The two block orders on the graph give the source weight and the integral over fibers. -/
private theorem map_fiber_integral (perm : eulerPermutationStatement.{u,v,w})
    (ho : IsOMinimal E) {m n : ℕ} {s : Set (Fin m → F)} {f : s → (Fin n → F)}
    (hf : DefinableMap E f) :
    let g := fun y : Fin n → F =>
      Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic {x : Fin m → F | ∃ hx : x ∈ s, f ⟨x, hx⟩ = y}
    HasDefinableLevels E g ∧ Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic s = Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral n g := by
  classical
  let r : Fin (m + n) ≃ Fin (n + m) := finAddFlip
  let p : (Fin (n + m) → F) → ℤ := fun z => eulerIndicator (mapGraph f) (z ∘ r)
  have hp : HasDefinableLevels E p :=
    levels_reindex (indicator_hasLevels (mapGraph_definable hf)) r
  have hxy (x : Fin m → F) (y : Fin n → F) : Fin.append y x ∘ r = Fin.append x y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [r, finAddFlip_apply_castAdd]
    · simp [r, finAddFlip_apply_natAdd]
  have hslice (y : Fin n → F) :
      (fun x => p (Fin.append y x)) =
        eulerIndicator {x : Fin m → F | ∃ hx : x ∈ s, f ⟨x, hx⟩ = y} := by
    funext x
    simp only [p, hxy, eulerIndicator, Set.indicator, mem_mapGraph_append, mem_ofPred_eq]
  obtain ⟨hg, hg'⟩ := eulerFiberIntegral E ho p hp
  simp only [hslice] at hg hg'
  refine ⟨hg, ?_⟩
  calc
    _ = Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic (mapGraph f) := (mapGraph_integral ho hf).symm
    _ = Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral (n + m) p :=
      (integral_reindex perm ho (Nat.add_comm m n) r _ (indicator_hasLevels (mapGraph_definable hf))).symm
    _ = _ := hg'

private theorem map_fibers_of_permutation (perm : eulerPermutationStatement.{u,v,w}) :
    eulerMapFibersStatement.{u,v,w} := by
  intro F _ _ _ _ E ho m n s f hf
  obtain ⟨hg, h⟩ := map_fiber_integral perm ho hf
  exact ⟨hg, h.trans (eulerIntegralLevels E ho _ hg)⟩

private theorem bijection_of_permutation (perm : eulerPermutationStatement.{u,v,w}) :
    eulerBijectionStatement.{u,v,w} := by
  intro F _ _ _ _ E ho m n s t f hf
  obtain ⟨_, h⟩ := map_fiber_integral perm ho hf
  refine h.trans ?_
  change Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral n _ = Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral n (eulerIndicator t)
  congr 1
  funext y
  classical
  by_cases hy : y ∈ t
  · have he : {x : Fin m → F | ∃ hx : x ∈ s, (f ⟨x, hx⟩).val = y} =
        { (f.symm ⟨y, hy⟩).val } := by
      ext x
      constructor
      · rintro ⟨hx, hxy⟩
        exact congrArg Subtype.val (f.injective (Subtype.ext (hxy.trans
          (congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩)).symm)))
      · intro hx
        change x = (f.symm ⟨y, hy⟩).val at hx
        subst x
        exact ⟨(f.symm ⟨y, hy⟩).property, congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩)⟩
    simp [he, eulerCharacteristic_singleton, eulerIndicator, hy]
  · have he : {x : Fin m → F | ∃ hx : x ∈ s, (f ⟨x, hx⟩).val = y} = ∅ := by
      ext x
      exact ⟨fun ⟨hx, hxy⟩ => hy (hxy ▸ (f ⟨x, hx⟩).property), False.elim⟩
    simp [he, eulerCharacteristic_empty, eulerIndicator, hy]


section Plane
open private dLt from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private openInterval_ordConnected from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C06_01
open private definableLevelCarriers compatible_cell_subset from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellStep
open private stackCell_band_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerIntegral

private local instance eulerSwapTopology : TopologicalSpace F := Preorder.topology F
private local instance eulerSwapOrderTopology : OrderTopology F := ⟨rfl⟩

omit [IsRealClosed F] in
private theorem open_has_neighbors {s : Set F} (hs : IsOpen s) {x : F} (hx : x ∈ s) :
    (∃ a ∈ s, a < x) ∧ ∃ b ∈ s, x < b := by
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hs.mem_nhds hx)
  obtain ⟨p, hap, hpx⟩ := exists_between hab.1
  obtain ⟨q, hxq, hqb⟩ := exists_between hab.2
  exact ⟨⟨p, hsub ⟨hap, hpx.trans hab.2⟩, hpx⟩,
    ⟨q, hsub ⟨hab.1.trans hxq, hqb⟩, hxq⟩⟩

private theorem unary_open_convex (ho : IsOMinimal E) {s : Set F}
    (hd : Definable₁ E s) (ho' : IsOpen s) (hc : OrdConnected s) (hne : s.Nonempty) :
    Specs.JointGeometry.GEO13_EulerIntegral.unaryEulerIntegral (eulerIndicator s) = -1 := by
  obtain ⟨a, ha, ha'⟩ : ∃ a : WithBot F, (∀ x ∈ s, a < (x : WithBot F)) ∧
      ∀ x : F, a < (x : WithBot F) → ∃ y ∈ s, y < x := by
    by_cases hb : BddBelow s
    · obtain ⟨a, ha⟩ := exists_isGLB_of_definable E ho hd hne hb
      refine ⟨a, fun x hx => WithBot.coe_lt_coe.mpr ?_, fun x hx => ?_⟩
      · obtain ⟨z, hz, hzx⟩ := (open_has_neighbors ho' hx).1
        exact (ha.1 hz).trans_lt hzx
      · obtain ⟨z, hz, _, hzx⟩ := ha.exists_between (WithBot.coe_lt_coe.mp hx)
        exact ⟨z, hz, hzx⟩
    · exact ⟨⊥, fun _ _ => WithBot.bot_lt_coe _, fun x _ => not_bddBelow_iff.mp hb x⟩
  obtain ⟨b, hb, hb'⟩ : ∃ b : WithTop F, (∀ x ∈ s, (x : WithTop F) < b) ∧
      ∀ x : F, (x : WithTop F) < b → ∃ y ∈ s, x < y := by
    by_cases hb : BddAbove s
    · obtain ⟨b, hb⟩ := exists_isLUB_of_definable E ho hd hne hb
      refine ⟨b, fun x hx => WithTop.coe_lt_coe.mpr ?_, fun x hx => ?_⟩
      · obtain ⟨z, hz, hzx⟩ := (open_has_neighbors ho' hx).2
        exact hzx.trans_le (hb.1 hz)
      · obtain ⟨z, hz, hzx, _⟩ := hb.exists_between (WithTop.coe_lt_coe.mp hx)
        exact ⟨z, hz, hzx⟩
    · exact ⟨⊤, fun _ _ => WithTop.coe_lt_top _, fun x _ => not_bddAbove_iff.mp hb x⟩
  have he : s = openInterval a b := by
    ext x
    refine ⟨fun hx => ⟨ha x hx, hb x hx⟩, fun hx => ?_⟩
    obtain ⟨y, hy, hyx⟩ := ha' x hx.1
    obtain ⟨z, hz, hxz⟩ := hb' x hx.2
    exact hc.out hy hz ⟨hyx.le, hxz.le⟩
  rw [he]
  exact unaryEulerIntegral_openInterval a b (he ▸ hne)

private def planarFlip (z : Fin 2 → F) : Fin 2 → F := ![z 1, z 0]

private theorem definable_planarFlip {A : Set (Fin 2 → F)} (h : Definable E A) :
    Definable E (planarFlip ⁻¹' A) := by
  letI := E.interpretation
  have he (z : Fin 2 → F) : planarFlip z = z ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i <;> simp [planarFlip]
  rw [show (planarFlip : (Fin 2 → F) → (Fin 2 → F)) = fun z => z ∘ Equiv.swap 0 1 from funext he]
  exact Set.Definable.preimage_comp (Equiv.swap (0 : Fin 2) 1) h

private def Balanced (A : Set (Fin 2 → F)) : Prop :=
  Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic A = Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic (planarFlip ⁻¹' A)

private theorem balanced_union {ι : Type*} (ho : IsOMinimal E) (I : Finset ι)
    (A : ι → Set (Fin 2 → F)) (hd : ∀ i ∈ I, Definable E (A i))
    (hdis : (I : Set ι).PairwiseDisjoint A) (hbal : ∀ i ∈ I, Balanced (A i)) :
    Balanced (⋃ i ∈ I, A i) := by
  unfold Balanced
  simp only [Set.preimage_iUnion]
  rw [eulerCharacteristic_biUnion ho I A hd hdis,
    eulerCharacteristic_biUnion ho I _ (fun i hi => definable_planarFlip (hd i hi))]
  · exact Finset.sum_congr rfl hbal
  · intro i hi j hj hij
    exact (hdis hi hj hij).preimage planarFlip

private theorem balanced_diff (ho : IsOMinimal E) {A B : Set (Fin 2 → F)}
    (hA : Definable E A) (hB : Definable E B) (hsub : B ⊆ A)
    (ha : Balanced A) (hb : Balanced B) : Balanced (A \ B) := by
  letI := E.interpretation
  have hh := eulerAdditive E ho _ _ (hA.sdiff hB) hB disjoint_sdiff_left
  have hh' := eulerAdditive E ho _ _
    (definable_planarFlip (hA.sdiff hB)) (definable_planarFlip hB)
    ((disjoint_sdiff_left (s := B) (t := A)).preimage planarFlip)
  have he : (A \ B) ∪ B = A := sdiff_union_of_subset hsub
  rw [he] at hh
  have he' : (planarFlip ⁻¹' (A \ B)) ∪ (planarFlip ⁻¹' B) = planarFlip ⁻¹' A := by
    rw [← preimage_union, he]
  rw [he'] at hh'
  unfold Balanced at *
  omega

omit [IsRealClosed F] in
private theorem unary_indicator_empty :
    Specs.JointGeometry.GEO13_EulerIntegral.unaryEulerIntegral (eulerIndicator (∅ : Set F)) = 0 := by
  simp only [eulerIndicator, indicator_empty, unaryIntegral_const, neg_zero]

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem characteristic_plane (A : Set (Fin 2 → F)) :
    Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic A =
      Specs.JointGeometry.GEO13_EulerIntegral.unaryEulerIntegral (fun x => Specs.JointGeometry.GEO13_EulerIntegral.unaryEulerIntegral (eulerIndicator {y | ![x, y] ∈ A})) := by
  change Specs.JointGeometry.GEO13_EulerIntegral.unaryEulerIntegral (fun x => Specs.JointGeometry.GEO13_EulerIntegral.unaryEulerIntegral
    (fun y => eulerIndicator A (Fin.snoc (Fin.snoc Fin.elim0 x) y))) = _
  congr 1
  funext x
  congr 1
  funext y
  rw [snoc_pair]
  have he : Fin.append Fin.elim0 (![x, y] : Fin 2 → F) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  rfl

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem characteristic_plane_flip (A : Set (Fin 2 → F)) :
    Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic (planarFlip ⁻¹' A) =
      Specs.JointGeometry.GEO13_EulerIntegral.unaryEulerIntegral (fun y => Specs.JointGeometry.GEO13_EulerIntegral.unaryEulerIntegral (eulerIndicator {x | ![x, y] ∈ A})) := by
  rw [characteristic_plane]
  rfl

private theorem balanced_product (ho : IsOMinimal E) {s t : Set F}
    (hs : Definable₁ E s) (ht : Definable₁ E t) :
    Balanced {z : Fin 2 → F | z 0 ∈ s ∧ z 1 ∈ t} := by
  have rect (a b : Set F) : Set.image2 Fin.append {z : Fin 1 → F | z 0 ∈ a}
      {z : Fin 1 → F | z 0 ∈ b} = {z : Fin 2 → F | z 0 ∈ a ∧ z 1 ∈ b} := by
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨hx, hy⟩
    · rintro ⟨ha, hb⟩
      refine ⟨fun _ => z 0, ha, fun _ => z 1, hb, ?_⟩
      funext i
      fin_cases i <;> rfl
  have hf : planarFlip ⁻¹' {z : Fin 2 → F | z 0 ∈ s ∧ z 1 ∈ t} =
      {z : Fin 2 → F | z 0 ∈ t ∧ z 1 ∈ s} := by
    ext z
    exact and_comm
  rw [Balanced, hf, ← rect, ← rect, eulerProduct E ho _ _ hs ht, eulerProduct E ho _ _ ht hs, mul_comm]


local notation "Uχ" => Specs.JointGeometry.GEO13_EulerIntegral.unaryEulerIntegral
local notation "χ" => Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic
open private definableVerticalFiber verticalFiber from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellStep
open private definable_openInterval from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C06_01
open private unaryIndicator_hasGerms eulerGerms_linear from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerIntegral

private def graphPlane (s : Set F) (f : F → F) : Set (Fin 2 → F) :=
  {z | z 0 ∈ s ∧ f (z 0) = z 1}

private def aboveGraph (s : Set F) (f : F → F) : Set (Fin 2 → F) :=
  {z | z 0 ∈ s ∧ f (z 0) < z 1}

private theorem planar_project {A : Set (Fin 2 → F)} (hA : Definable E A) :
    Definable₁ E {y | ∃ x, ![x, y] ∈ A} := by
  have h := dPull (P := fun z => z ∈ A) hA (![Sum.inr 0, Sum.inl 0] : Fin 2 → Fin 1 ⊕ Fin 1)
  refine dCongr (dEx h) fun z => ?_
  change (∃ x, ![x, z 0] ∈ A) ↔ ∃ x : Fin 1 → F, Sum.elim z x ∘ _ ∈ A
  have he (x : Fin 1 → F) :
      Sum.elim z x ∘ (![Sum.inr 0, Sum.inl 0] : Fin 2 → Fin 1 ⊕ Fin 1) = ![x 0, z 0] := by
    funext i
    fin_cases i <;> rfl
  simp only [he]
  exact ⟨fun ⟨a, ha⟩ => ⟨fun _ => a, ha⟩, fun ⟨a, ha⟩ => ⟨a 0, ha⟩⟩

private theorem planar_horizontal {A : Set (Fin 2 → F)} (hA : Definable E A) (y : F) :
    Definable₁ E {x | ![x, y] ∈ A} := by
  have he (x : F) : Fin.snoc (α := fun _ => F) (fun _ : Fin 1 => y) x = ![y, x] := by
    funext i
    fin_cases i <;> rfl
  have h := definableVerticalFiber (definable_planarFlip hA) (fun _ : Fin 1 => y)
  change Definable E {x : Fin 1 → F |
    planarFlip (Fin.snoc (α := fun _ => F) (fun _ => y) (x 0)) ∈ A} at h
  have hflip (x : F) : planarFlip ![y, x] = ![x, y] := rfl
  change Definable E {x : Fin 1 → F | ![x 0, y] ∈ A}
  simpa only [he, hflip] using h

private theorem aboveGraph_definable {s : Set F} {f : F → F}
    (hf : Definable E (graphPlane s f)) : Definable E (aboveGraph s f) := by
  have h := dPull (P := fun z => z ∈ graphPlane s f) hf
    (![Sum.inl 0, Sum.inr 0] : Fin 2 → Fin 2 ⊕ Fin 1)
  refine dCongr (dEx (dAnd h (dLt (Sum.inr 0) (Sum.inl 1)))) fun z => ?_
  change (z 0 ∈ s ∧ f (z 0) < z 1) ↔
    ∃ y : Fin 1 → F, (z 0 ∈ s ∧ f (z 0) = y 0) ∧ y 0 < z 1
  exact ⟨fun ⟨hx, hlt⟩ => ⟨fun _ => f (z 0), ⟨hx, rfl⟩, hlt⟩,
    fun ⟨_, ⟨hx, he⟩, hlt⟩ => ⟨hx, he ▸ hlt⟩⟩

private theorem unary_neg_indicator (ho : IsOMinimal E) {s : Set F} (hs : Definable₁ E s) :
    Uχ (fun x => -eulerIndicator s x) = -Uχ (eulerIndicator s) := by
  have h := unaryIndicator_hasGerms ho hs
  simpa only [neg_one_mul, one_mul, zero_mul, add_zero] using (eulerGerms_linear h h (-1) 0).2

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem unary_weights {s : Set F} {f : F → ℤ} {k : ℤ}
    (hin : ∀ x ∈ s, f x = k) (hout : ∀ x ∉ s, f x = 0) :
    f = fun x => k * eulerIndicator s x := by
  classical
  funext x
  by_cases hx : x ∈ s <;> simp [eulerIndicator, hx, hin, hout]

private theorem balanced_graph_monotone (ho : IsOMinimal E) {s : Set F} {f : F → F}
    (hs : Definable₁ E s) (hf : Definable E (graphPlane s f)) (hne : s.Nonempty)
    (hopen : IsOpen s) (hord : OrdConnected s) (hcont : ContinuousOn f s)
    (hmono : StrictMonoOn f s ∨ StrictAntiOn f s) :
    Balanced (graphPlane s f) := by
  let R := {y | ∃ x, ![x, y] ∈ graphPlane s f}
  have hR : Definable₁ E R := planar_project hf
  have heR : R = range (fun x : s => f x) := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨⟨x, hx⟩, hxy⟩, fun ⟨x, hxy⟩ => ⟨x, x.property, hxy⟩⟩
  have hdm : DefinableMap E
      (fun x : {v : Fin 1 → F | v 0 ∈ s} => fun _ : Fin 1 => f (x.val 0)) := by
    letI := E.interpretation
    refine dCongr (Set.Definable.preimage_comp
      (![Sum.inl 0, Sum.inr 0] : Fin 2 → Fin 1 ⊕ Fin 1) hf) fun z => ?_
    change (∃ x : {v : Fin 1 → F | v 0 ∈ s},
      z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = fun _ => f (x.val 0)) ↔ _
    constructor
    · rintro ⟨x, hx, hy⟩
      have he : z (Sum.inl 0) = x.val 0 := congrFun hx 0
      change z (Sum.inl 0) ∈ s ∧ f (z (Sum.inl 0)) = z (Sum.inr 0)
      rw [he]
      exact ⟨x.property, (congrFun hy 0).symm⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨z ∘ Sum.inl, hx⟩, rfl, funext fun j => by rw [Fin.eq_zero j]; exact hy.symm⟩
  have hRc : OrdConnected R := by
    rw [heR]
    exact definable_intermediate_value E ho hord _ hdm (continuousOn_iff_continuous_domRestrict.mp hcont)
  have hRo : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ s, f x = y := hy
    obtain ⟨⟨a, ha, hax⟩, b, hb, hxb⟩ := open_has_neighbors hopen hx
    have haR : f a ∈ R := ⟨a, ha, rfl⟩
    have hbR : f b ∈ R := ⟨b, hb, rfl⟩
    rcases hmono with hm | hm
    · exact Filter.mem_of_superset (Ioo_mem_nhds (hm ha hx hax) (hm hx hb hxb))
        (fun _ hz => hRc.out haR hbR ⟨hz.1.le, hz.2.le⟩)
    · exact Filter.mem_of_superset (Ioo_mem_nhds (hm hx hb hxb) (hm ha hx hax))
        (fun _ hz => hRc.out hbR haR ⟨hz.1.le, hz.2.le⟩)
  have hL : (fun x => Uχ (eulerIndicator {y | ![x, y] ∈ graphPlane s f})) = eulerIndicator s := by
    have hl (x : F) (hx : x ∈ s) : {y | ![x, y] ∈ graphPlane s f} = {f x} := by
      ext y
      exact ⟨fun hy => hy.2.symm, fun hy => ⟨hx, hy.symm⟩⟩
    have hr (x : F) (hx : x ∉ s) : {y | ![x, y] ∈ graphPlane s f} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => hx h.1
    simpa only [Int.one_mul] using unary_weights (k := 1)
      (fun x hx => (hl x hx).symm ▸ unaryEulerIntegral_singleton (f x))
      (fun x hx => (hr x hx).symm ▸ unary_indicator_empty)
  have hH : (fun y => Uχ (eulerIndicator {x | ![x, y] ∈ graphPlane s f})) = eulerIndicator R := by
    have hl (y : F) (hy : y ∈ R) : ∃ x, {a | ![a, y] ∈ graphPlane s f} = {x} := by
      obtain ⟨x, hx, hxy⟩ : ∃ x ∈ s, f x = y := hy
      refine ⟨x, ?_⟩
      ext a
      constructor
      · intro ha
        change a ∈ s ∧ f a = y at ha
        rcases hmono with hm | hm
        · exact hm.injOn ha.1 hx (ha.2.trans hxy.symm)
        · exact hm.injOn ha.1 hx (ha.2.trans hxy.symm)
      · rintro (rfl : a = x)
        exact ⟨hx, hxy⟩
    have hr (y : F) (hy : y ∉ R) : {x | ![x, y] ∈ graphPlane s f} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => hy ⟨x, hx⟩
    simpa only [Int.one_mul] using unary_weights (k := 1)
      (fun y hy => by obtain ⟨x, hx⟩ := hl y hy; rw [hx]; exact unaryEulerIntegral_singleton x)
      (fun y hy => (hr y hy).symm ▸ unary_indicator_empty)
  rw [Balanced, characteristic_plane, characteristic_plane_flip, hL, hH,
    unary_open_convex ho hs hopen hord hne, unary_open_convex ho hR hRo hRc]
  obtain ⟨x, hx⟩ := hne
  exact ⟨f x, x, hx, rfl⟩

private theorem balanced_above_monotone (ho : IsOMinimal E) {s : Set F} {f : F → F}
    (hs : Definable₁ E s) (hf : Definable E (graphPlane s f)) (hne : s.Nonempty)
    (hopen : IsOpen s) (hord : OrdConnected s) (hcont : ContinuousOn f s)
    (hmono : MonotoneOn f s ∨ AntitoneOn f s) :
    Balanced (aboveGraph s f) := by
  let R := {y | ∃ x, ![x, y] ∈ aboveGraph s f}
  have hA := aboveGraph_definable hf
  have hR : Definable₁ E R := planar_project hA
  have hRe : R = ⋃ x : s, Ioi (f x) := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => mem_iUnion.mpr ⟨⟨x, hx⟩, hxy⟩, fun hy => by
      obtain ⟨x, hx⟩ := mem_iUnion.mp hy
      exact ⟨x, x.property, hx⟩⟩
  have hRo : IsOpen R := hRe.symm ▸ isOpen_iUnion (fun _ => isOpen_Ioi)
  have hRc : OrdConnected R := by
    constructor
    intro a ha b _ y hy
    obtain ⟨x, hx, hxa⟩ : ∃ x ∈ s, f x < a := ha
    exact ⟨x, hx, hxa.trans_le hy.1⟩
  have hL : (fun x => Uχ (eulerIndicator {y | ![x, y] ∈ aboveGraph s f})) =
      (fun x => -eulerIndicator s x) := by
    have hl (x : F) (hx : x ∈ s) : {y | ![x, y] ∈ aboveGraph s f} = Ioi (f x) := by
      ext y
      exact and_iff_right hx
    have hr (x : F) (hx : x ∉ s) : {y | ![x, y] ∈ aboveGraph s f} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => hx h.1
    simpa only [Int.neg_one_mul] using unary_weights (k := -1)
      (fun x hx => by
        rw [hl x hx]
        rw [show Ioi (f x) = openInterval (f x : WithBot F) ⊤ from by
          ext t
          simp [Specs.JointGeometry.GEO13_OMin.openInterval]]
        exact unaryEulerIntegral_openInterval (f x : WithBot F) ⊤
          (by obtain ⟨b, hb⟩ := exists_gt (f x); exact ⟨b, WithBot.coe_lt_coe.mpr hb, WithTop.coe_lt_top _⟩))
      (fun x hx => (hr x hx).symm ▸ unary_indicator_empty)
  have hH : (fun y => Uχ (eulerIndicator {x | ![x, y] ∈ aboveGraph s f})) =
      (fun y => -eulerIndicator R y) := by
    have hl (y : F) (hy : y ∈ R) : Uχ (eulerIndicator {x | ![x, y] ∈ aboveGraph s f}) = -1 := by
      let T := {x | ![x, y] ∈ aboveGraph s f}
      have hTo : IsOpen T := by
        have he : T = Subtype.val '' ((fun x : s => f x) ⁻¹' Iio y) := by
          ext x
          exact ⟨fun ⟨hx, hxy⟩ => ⟨⟨x, hx⟩, hxy, rfl⟩, fun ⟨a, ha, he⟩ => he ▸ ⟨a.property, ha⟩⟩
        rw [he]
        exact hopen.isOpenMap_subtype_val _ (isOpen_Iio.preimage
          (continuousOn_iff_continuous_domRestrict.mp hcont))
      have hTc : OrdConnected T := by
        constructor
        intro a ha b hb x hx
        have hxs := hord.out ha.1 hb.1 hx
        refine ⟨hxs, ?_⟩
        rcases hmono with hm | hm
        · exact (hm hxs hb.1 hx.2).trans_lt hb.2
        · exact (hm ha.1 hxs hx.1).trans_lt ha.2
      exact unary_open_convex ho (planar_horizontal hA y) hTo hTc hy
    have hr (y : F) (hy : y ∉ R) : {x | ![x, y] ∈ aboveGraph s f} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => hy ⟨x, hx⟩
    simpa only [Int.neg_one_mul] using unary_weights (k := -1) hl
      (fun y hy => (hr y hy).symm ▸ unary_indicator_empty)
  rw [Balanced, characteristic_plane, characteristic_plane_flip, hL, hH,
    unary_neg_indicator ho hs, unary_neg_indicator ho hR,
    unary_open_convex ho hs hopen hord hne, unary_open_convex ho hR hRo hRc]
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := exists_gt (f x)
  exact ⟨y, x, hx, hy⟩


private def unaryCellSet (c : Cell F 1) : Set F := {x | (fun _ : Fin 1 => x) ∈ c.carrier}

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem unaryCell_coord (c : Cell F 1) (x : Fin 1 → F) :
    x 0 ∈ unaryCellSet c ↔ x ∈ c.carrier := by
  have he : (fun _ : Fin 1 => x 0) = x := funext fun i => by rw [Fin.eq_zero i]
  exact he ▸ Iff.rfl

private theorem unaryCell_definable {c : Cell F 1} (hc : Definable E c.carrier) :
    Definable₁ E (unaryCellSet c) := by
  letI := E.interpretation
  exact Set.Definable.preimage_comp (fun _ : Fin 1 => (0 : Fin 1)) hc

omit [IsRealClosed F] in
private theorem unaryCell_shape {cells : Set (Cell F 1)} (L : CylindricalLevels F cells)
    (c : cells) :
    (∃ a, unaryCellSet c.val = {a}) ∨
      (unaryCellSet c.val).Nonempty ∧ IsOpen (unaryCellSet c.val) ∧ OrdConnected (unaryCellSet c.val) := by
  cases L with
  | succ prev stackOf =>
    obtain ⟨base, j, hc⟩ := c.property
    let s := stackOf base
    have hbase : Fin.elim0 ∈ base.val.carrier := by
      obtain ⟨x, hx⟩ := decompositionCellNonempty ⟨_, prev⟩ base
      exact Subsingleton.elim x Fin.elim0 ▸ hx
    let b : base.val.carrier := ⟨Fin.elim0, hbase⟩
    have he (t : F) : (fun _ : Fin 1 => t) = Fin.snoc (α := fun _ => F) Fin.elim0 t := by
      funext i
      fin_cases i
      rfl
    cases j with
    | inl j =>
      left
      refine ⟨s.cut j b, ?_⟩
      ext t
      change (fun _ : Fin 1 => t) ∈ c.val.carrier ↔ _
      rw [hc, he]
      change (∃ h : Fin.init (Fin.snoc (α := fun _ => F) Fin.elim0 t) ∈ base.val.carrier,
        Fin.snoc (α := fun _ => F) Fin.elim0 t (Fin.last 0) = s.cut j ⟨_, h⟩) ↔ _
      simp only [Fin.init_snoc, Fin.snoc_last, mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hbase, h⟩⟩
    | inr j =>
      right
      have hu : unaryCellSet c.val = cutBand (fun i => s.cut i b) j := by
        ext t
        change (fun _ : Fin 1 => t) ∈ c.val.carrier ↔ _
        rw [hc, he]
        exact stackCell_band_iff s b j t
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hx⟩ := decompositionCellNonempty ⟨_, .succ prev stackOf⟩ c
        exact ⟨x 0, (unaryCell_coord c.val x).mpr hx⟩
      · rw [hu]
        constructor
        · classical
          have heq : cutBand (fun i => s.cut i b) j =
              (⋂ i : Fin s.count, if i.val < j.val then Ioi (s.cut i b) else Iio (s.cut i b)) := by
            ext t
            simp only [cutBand, mem_ofPred_eq, mem_iInter]
            constructor
            · rintro ⟨hl, hu⟩ i
              split_ifs with h
              · exact hl i h
              · exact hu i (Nat.le_of_not_gt h)
            · intro h
              exact ⟨fun i hi => by simpa only [ite_eq_left hi, mem_Ioi] using h i,
                fun i hi => by simpa only [ite_eq_right (Nat.not_lt.mpr hi), mem_Iio] using h i⟩
          rw [heq]
          apply isOpen_iInter_of_finite
          intro i
          split_ifs <;> first | exact isOpen_Ioi | exact isOpen_Iio
        · constructor
          intro a ha b' hb x hx
          exact ⟨fun i hi => (ha.1 i hi).trans_le hx.1, fun i hi => hx.2.trans_lt (hb.2 i hi)⟩

/-- Refine the scalar domain by the monotonicity cuts and use finite additivity. -/
private theorem graph_and_above_balanced (ho : IsOMinimal E) {s : Set F} {f : F → F}
    (hs : Definable₁ E s) (hc : OrdConnected s) (hf : Definable E (graphPlane s f)) :
    Balanced (graphPlane s f) ∧ Balanced (aboveGraph s f) := by
  classical
  letI := E.interpretation
  obtain ⟨cuts, _, hcuts⟩ := (monotonicity_and_one_sided_limits E ho hc hf).1
  let S : Set (Fin 1 → F) := {z | z 0 ∈ s}
  let C : Set (Fin 1 → F) := {z | z 0 ∈ (cuts : Set F)}
  have hCfin : C.Finite := cuts.finite_toSet.preimage
    ((show Function.Injective (fun z : Fin 1 → F => z 0) from
      fun _ _ h => funext fun j => by simpa only [Fin.eq_zero j] using h)).injOn
  have hC : Definable E C := by
    have he : C = ⋃ a : cuts, {(fun _ : Fin 1 => a.val)} := by
      ext x
      simp only [C, mem_ofPred_eq, mem_iUnion, mem_singleton_iff]
      exact ⟨fun hx => ⟨⟨x 0, hx⟩, funext fun j => by rw [Fin.eq_zero j]⟩,
        fun ⟨a, ha⟩ => by rw [ha]; exact a.property⟩
    rw [he]
    apply Set.definable_iUnion_of_finite
    intro a
    have he' : {(fun _ : Fin 1 => a.val)} = {z : Fin 1 → F | z 0 = a.val} := by
      ext z
      exact ⟨fun h => congrFun h 0, fun h => funext fun j => by simpa only [Fin.eq_zero j, mem_ofPred_eq] using h⟩
    rw [he']
    exact Set.Definable.singleton_of_mem E.language (mem_univ a.val)
  obtain ⟨d, hd, hcompat⟩ := cell_decomposition E ho 1 {S, C}
    ((finite_singleton C).insert S) (by
      intro A hA
      rcases hA with hA | hA
      · exact hA.symm ▸ hs
      · exact (mem_singleton_iff.mp hA).symm ▸ hC)
  letI := (decompositionFinite d).fintype
  let I := Finset.univ.filter (fun c : d.1 => c.val.carrier ⊆ S)
  have hcdef (c : d.1) : Definable₁ E (unaryCellSet c.val) :=
    unaryCell_definable (definableLevelCarriers d.2 hd c.val c.property)
  have hcells (c : d.1) (hi : c ∈ I) : unaryCellSet c.val ⊆ s := by
    intro x hx
    exact (Finset.mem_filter.mp hi).2 hx
  have hsubgraph (c : d.1) (hi : c ∈ I) :
      Definable E (graphPlane (unaryCellSet c.val) f) := by
    refine dCongr (dAnd hf (dPull (P := fun x : Fin 1 → F => x 0 ∈ unaryCellSet c.val)
      (hcdef c) (fun _ => (0 : Fin 2)))) fun z => ?_
    exact ⟨fun ⟨hx, hy⟩ => ⟨⟨hcells c hi hx, hy⟩, hx⟩,
      fun ⟨⟨_, hy⟩, hx⟩ => ⟨hx, hy⟩⟩
  have hb (c : d.1) (hi : c ∈ I) : Balanced (graphPlane (unaryCellSet c.val) f) ∧
      Balanced (aboveGraph (unaryCellSet c.val) f) := by
    let T := unaryCellSet c.val
    change Balanced (graphPlane T f) ∧ Balanced (aboveGraph T f)
    have hdt : Definable₁ E T := hcdef c
    have hdf := hsubgraph c hi
    have hsng (a : F) : Definable₁ E ({a} : Set F) :=
      Set.Definable.singleton_of_mem E.language (mem_univ a)
    have hIoi (a : F) : Definable₁ E (Ioi a) := by
      rw [show Ioi a = openInterval (a : WithBot F) ⊤ from by
        ext t; simp [Specs.JointGeometry.GEO13_OMin.openInterval]]
      exact definable_openInterval E _ _
    rcases unaryCell_shape d.2 c with ⟨a, he⟩ | ⟨hne, hto, htc⟩
    · have he' : T = {a} := he
      rw [he']
      constructor
      · have hg : graphPlane {a} f = {z : Fin 2 → F | z 0 ∈ ({a} : Set F) ∧ z 1 ∈ ({f a} : Set F)} := by
          ext z
          by_cases hz : z 0 = a <;> simp [graphPlane, hz, eq_comm (a := z 1)]
        rw [hg]
        exact balanced_product ho (hsng a) (hsng (f a))
      · have hg : aboveGraph {a} f = {z : Fin 2 → F | z 0 ∈ ({a} : Set F) ∧ z 1 ∈ Ioi (f a)} := by
          ext z
          by_cases hz : z 0 = a <;> simp [aboveGraph, hz]
        rw [hg]
        exact balanced_product ho (hsng a) (hIoi (f a))
    · have hnot : T ⊆ s \ (cuts : Set F) := by
        intro x hx
        refine ⟨hcells c hi hx, fun hcut => ?_⟩
        have hsub := compatible_cell_subset hcompat (by simp : C ∈ ({S, C} : Set (Set (Fin 1 → F))))
          c (show (fun _ : Fin 1 => x) ∈ c.val.carrier from hx) (show (fun _ : Fin 1 => x) ∈ C from hcut)
        have hTfin : T.Finite := (hCfin.subset hsub).preimage
          ((show Function.Injective (fun x : F => fun _ : Fin 1 => x) from
            fun _ _ h => congrFun h (0 : Fin 1))).injOn
        obtain ⟨a, b, hab, hab'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hto.mem_nhds hx)
        exact (Set.Ioo_infinite (hab.1.trans hab.2)) (hTfin.subset hab')
      obtain ⟨hcont, hmono⟩ := hcuts T hne htc hnot
      rcases hmono with ⟨a, ha⟩ | hmono | hmono
      · have hg : graphPlane T f = {z : Fin 2 → F | z 0 ∈ T ∧ z 1 ∈ ({a} : Set F)} := by
          ext z
          by_cases hz : z 0 ∈ T <;> simp [graphPlane, hz, ha, eq_comm]
        have hu : aboveGraph T f = {z : Fin 2 → F | z 0 ∈ T ∧ z 1 ∈ Ioi a} := by
          ext z
          by_cases hz : z 0 ∈ T <;> simp [aboveGraph, hz, ha]
        rw [hg, hu]
        exact ⟨balanced_product ho hdt (hsng a), balanced_product ho hdt (hIoi a)⟩
      · exact ⟨balanced_graph_monotone ho hdt hdf hne hto htc hcont (.inl hmono),
          balanced_above_monotone ho hdt hdf hne hto htc hcont (.inl hmono.monotoneOn)⟩
      · exact ⟨balanced_graph_monotone ho hdt hdf hne hto htc hcont (.inr hmono),
          balanced_above_monotone ho hdt hdf hne hto htc hcont (.inr hmono.antitoneOn)⟩
  have assemble (R : F → F → Prop) (hD : ∀ c ∈ I, Definable E
      {z : Fin 2 → F | z 0 ∈ unaryCellSet c.val ∧ R (z 0) (z 1)})
      (hB : ∀ c ∈ I, Balanced {z : Fin 2 → F | z 0 ∈ unaryCellSet c.val ∧ R (z 0) (z 1)}) :
      Balanced {z : Fin 2 → F | z 0 ∈ s ∧ R (z 0) (z 1)} := by
    let A (c : d.1) := {z : Fin 2 → F | z 0 ∈ unaryCellSet c.val ∧ R (z 0) (z 1)}
    have he : (⋃ c ∈ I, A c) = {z : Fin 2 → F | z 0 ∈ s ∧ R (z 0) (z 1)} := by
      ext z
      simp only [mem_iUnion, mem_ofPred_eq, A]
      constructor
      · rintro ⟨c, hi, hx, hy⟩
        exact ⟨hcells c hi hx, hy⟩
      · rintro ⟨hx, hy⟩
        obtain ⟨c, hc, _⟩ := decompositionPartition d (fun _ => z 0)
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, compatible_cell_subset hcompat
          (by simp : S ∈ ({S, C} : Set (Set (Fin 1 → F)))) c hc hx⟩, hc, hy⟩
    rw [← he]
    apply balanced_union ho I A hD _ hB
    intro a _ b _ hab
    change Disjoint (A a) (A b)
    rw [Set.disjoint_left]
    intro z ha hb'
    obtain ⟨_, _, huniq⟩ := decompositionPartition d (fun _ => z 0)
    exact hab ((huniq a ha.1).trans (huniq b hb'.1).symm)
  exact ⟨assemble (fun x y => f x = y) hsubgraph (fun c h => (hb c h).1),
    assemble (fun x y => f x < y) (fun c h => aboveGraph_definable (hsubgraph c h))
      (fun c h => (hb c h).2)⟩


private theorem balanced_disjoint_union (ho : IsOMinimal E) {A B : Set (Fin 2 → F)}
    (hA : Definable E A) (hB : Definable E B) (hd : Disjoint A B)
    (ha : Balanced A) (hb : Balanced B) : Balanced (A ∪ B) := by
  unfold Balanced at *
  rw [preimage_union, eulerAdditive E ho _ _ hA hB hd,
    eulerAdditive E ho _ _ (definable_planarFlip hA) (definable_planarFlip hB) (hd.preimage planarFlip),
    ha, hb]

/-- A band is the region above its lower cut with the upper graph and its strict upper
region removed. The missing lower and upper cuts give the whole cylinder and the empty
removed region, respectively. -/
private theorem balanced_stack (ho : IsOMinimal E) {base : Cell F 1}
    (s : Stack base) (hb : Definable E base.carrier)
    (hc : OrdConnected (unaryCellSet base))
    (hgraphs : ∀ i, Definable E (sectionCell s i).carrier)
    (j : Fin s.count ⊕ Fin (s.count + 1)) : Balanced (stackCell s j).carrier := by
  classical
  letI := E.interpretation
  let T := unaryCellSet base
  let f (i : Fin s.count) (x : F) := if h : x ∈ T then s.cut i ⟨fun _ => x, h⟩ else 0
  have hT : Definable₁ E T := unaryCell_definable hb
  have hg (i : Fin s.count) : graphPlane T (f i) = (sectionCell s i).carrier := by
    ext z
    have he : Fin.init z = fun _ : Fin 1 => z 0 := by
      funext a
      rw [Fin.eq_zero a]
      rfl
    change (z 0 ∈ T ∧ f i (z 0) = z 1) ↔ ∃ h : Fin.init z ∈ base.carrier,
      z (Fin.last 1) = s.cut i ⟨_, h⟩
    rw [he]
    by_cases hx : z 0 ∈ T
    · simp only [f, dite_eq_left hx, hx, true_and, show Fin.last 1 = (1 : Fin 2) from by decide]
      exact ⟨fun h => ⟨hx, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
    · simp [f, hx, show (fun _ : Fin 1 => z 0) ∉ base.carrier from hx]
  have hfg i : Definable E (graphPlane T (f i)) := hg i ▸ hgraphs i
  have hbal i := graph_and_above_balanced ho hT hc (hfg i)
  cases j with
  | inl i =>
    exact hg i ▸ (hbal i).1
  | inr j =>
    let L : Set (Fin 2 → F) := {z | z 0 ∈ T ∧ ∀ i : Fin s.count, i.val < j.val → f i (z 0) < z 1}
    let B : Set (Fin 2 → F) := {z | z 0 ∈ T ∧ ∃ i : Fin s.count, j.val ≤ i.val ∧ f i (z 0) ≤ z 1}
    have hm (x : F) (hx : x ∈ T) : StrictMono (fun i => f i x) := by
      simpa only [f, dite_eq_left hx] using s.strictMono_cut ⟨fun _ => x, hx⟩
    have hL : Definable E L ∧ Balanced L := by
      by_cases hj : 0 < j.val
      · let i : Fin s.count := ⟨j.val - 1, by omega⟩
        have hi : i.val < j.val := by change j.val - 1 < j.val; omega
        have he : L = aboveGraph T (f i) := by
          ext z
          exact ⟨fun ⟨hx, h⟩ => ⟨hx, h i hi⟩, fun ⟨hx, h⟩ =>
            ⟨hx, fun k hk => ((hm _ hx).monotone (show k ≤ i by
              change k.val ≤ j.val - 1
              omega)).trans_lt h⟩⟩
        rw [he]
        exact ⟨aboveGraph_definable (hfg i), (hbal i).2⟩
      · have he : L = {z : Fin 2 → F | z 0 ∈ T ∧ z 1 ∈ (univ : Set F)} := by
          ext z
          exact ⟨fun ⟨hx, _⟩ => ⟨hx, trivial⟩, fun ⟨hx, _⟩ =>
            ⟨hx, fun i hi => by omega⟩⟩
        rw [he]
        refine ⟨?_, balanced_product ho hT (show Definable₁ E univ from ?_)⟩
        · exact dCongr (dPull (P := fun x : Fin 1 → F => x 0 ∈ T) hT (fun _ => (0 : Fin 2)))
            (fun _ => and_iff_left (mem_univ _))
        · exact dCongr (Set.definable_univ : Definable E (univ : Set (Fin 1 → F))) (fun _ => Iff.rfl)
    have hB : Definable E B ∧ Balanced B := by
      by_cases hj : j.val < s.count
      · let i : Fin s.count := ⟨j.val, hj⟩
        have he : B = aboveGraph T (f i) ∪ graphPlane T (f i) := by
          ext z
          constructor
          · rintro ⟨hx, k, hk, hz⟩
            exact ((hm _ hx).monotone hk |>.trans hz).lt_or_eq.elim
              (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
          · rintro (⟨hx, hz⟩ | ⟨hx, hz⟩)
            · exact ⟨hx, i, le_rfl, hz.le⟩
            · exact ⟨hx, i, le_rfl, hz.le⟩
        have hdis : Disjoint (aboveGraph T (f i)) (graphPlane T (f i)) :=
          Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.ne h₂.2
        rw [he]
        exact ⟨(aboveGraph_definable (hfg i)).union (hfg i),
          balanced_disjoint_union ho (aboveGraph_definable (hfg i)) (hfg i) hdis (hbal i).2 (hbal i).1⟩
      · have he : B = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨_, i, hi, _⟩ => by
          have := i.isLt
          omega
        rw [he]
        exact ⟨Set.definable_empty, by simp [Balanced]⟩
    have hsub : B ⊆ L := by
      rintro z ⟨hx, i, hi, hz⟩
      exact ⟨hx, fun k hk => ((hm _ hx) (hk.trans_le hi)).trans_le hz⟩
    have he : (stackCell s (.inr j)).carrier = L \ B := by
      ext z
      have hinit : Fin.init z = fun _ : Fin 1 => z 0 := by
        funext a
        rw [Fin.eq_zero a]
        rfl
      change (∃ h : Fin.init z ∈ base.carrier, _) ↔ _
      simp only [hinit, show Fin.last 1 = (1 : Fin 2) from by decide]
      constructor
      · rintro ⟨hx, hl, hu⟩
        have hz : z 0 ∈ T := hx
        refine ⟨⟨hz, fun i hi => ?_⟩, fun ⟨_, i, hi, hle⟩ => ?_⟩
        · simpa only [f, dite_eq_left hz] using hl i hi
        · exact (not_le_of_gt (hu i hi)) (by simpa only [f, dite_eq_left hz] using hle)
      · rintro ⟨⟨hx, h⟩, hn⟩
        refine ⟨hx, fun i hi => ?_, fun i hi => ?_⟩
        · simpa only [f, dite_eq_left hx] using h i hi
        · have hh : z 1 < f i (z 0) := lt_of_not_ge fun hle => hn ⟨hx, i, hi, hle⟩
          simpa only [f, dite_eq_left hx] using hh
    rw [he]
    exact balanced_diff ho hL.1 hB.1 hsub hL.2 hB.2

private theorem balanced_definable (ho : IsOMinimal E)
    {A : Set (Fin 2 → F)} (hA : Definable E A) : Balanced A := by
  classical
  obtain ⟨d, hd, hcomp⟩ := cell_decomposition E ho 2 {A} (finite_singleton _) (by
    intro s hs
    exact (mem_singleton_iff.mp hs).symm ▸ hA)
  letI := (decompositionFinite d).fintype
  let I := Finset.univ.filter (fun c : d.1 => c.val.carrier ⊆ A)
  have hdecomp : A = ⋃ c ∈ I, (c : d.1).val.carrier := by
    ext z
    simp only [mem_iUnion]
    constructor
    · intro hz
      obtain ⟨c, hc, _⟩ := decompositionPartition d z
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        compatible_cell_subset hcomp (mem_singleton _) c hc hz⟩, hc⟩
    · rintro ⟨c, hi, hz⟩
      exact (Finset.mem_filter.mp hi).2 hz
  rw [hdecomp]
  apply balanced_union ho I (fun c => c.val.carrier)
    (fun c _ => definableLevelCarriers d.2 hd c.val c.property)
  · intro c _ c' _ hne
    change Disjoint c.val.carrier c'.val.carrier
    rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨_, _, hu⟩ := decompositionPartition d z
    exact hne ((hu c hz).trans (hu c' hz').symm)
  · intro c _
    rcases d with ⟨D, L⟩
    cases L with
    | succ prev stackOf =>
      obtain ⟨b, i, hi⟩ := c.property
      rw [hi]
      have hD := hd.1
      have hbase := definableLevelCarriers prev hD b.val b.property
      have hc : OrdConnected (unaryCellSet b.val) := by
        rcases unaryCell_shape prev b with ⟨a, ha⟩ | ⟨_, _, h⟩
        · rw [ha]
          exact ordConnected_singleton
        · exact h
      exact balanced_stack ho (stackOf b) hbase hc (hd.2 b) i

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem integral_plane (f : (Fin 2 → F) → ℤ) :
    Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral 2 f =
      Uχ (fun x => Uχ (fun y => f ![x, y])) := by
  change Uχ (fun x => Uχ (fun y => f (Fin.snoc (Fin.snoc Fin.elim0 x) y))) = _
  have he (x y : F) : Fin.snoc (α := fun _ => F) (Fin.snoc Fin.elim0 x) y = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  simp only [he]

theorem planarEulerInterchange : planarEulerInterchangeStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho f hf
  let g := fun z => f (planarFlip z)
  have hg : HasDefinableLevels E g :=
    ⟨hf.1.subset (range_comp_subset_range _ _),
      fun k => definable_planarFlip (hf.2 k)⟩
  have hr : hf.1.toFinset = hg.1.toFinset := by
    ext k
    simp only [Finite.mem_toFinset, mem_range]
    refine ⟨fun ⟨z, hz⟩ => ⟨planarFlip z, ?_⟩, fun ⟨z, hz⟩ => ⟨planarFlip z, hz⟩⟩
    have he : planarFlip (planarFlip z) = z := by
      funext i
      fin_cases i <;> rfl
    exact he ▸ hz
  have hInt : Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral 2 f =
      Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral 2 g := by
    rw [eulerIntegralLevels E ho f hf, eulerIntegralLevels E ho g hg, hr]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun a => k * a) (balanced_definable ho (hf.2 k))
  rw [integral_plane, integral_plane] at hInt
  exact hInt

end Plane

theorem eulerPermutation : eulerPermutationStatement.{u,v,w} :=
  permutation_of_planar planarEulerInterchange

theorem eulerBijection : eulerBijectionStatement.{u,v,w} :=
  bijection_of_permutation eulerPermutation

theorem eulerMapFibers : eulerMapFibersStatement.{u,v,w} :=
  map_fibers_of_permutation eulerPermutation


theorem eulerPartitionFibers : eulerPartitionFibersStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho m n k s f hf P hP hd c hc
  letI := E.interpretation
  let T := ⋃ i, P i
  have hT : Definable E T := Set.definable_iUnion_of_finite hP
  let s' := {x : Fin m → F | ∃ hx : x ∈ s, f ⟨x, hx⟩ ∈ T}
  let f' (x : s') := f ⟨x.val, x.property.choose⟩
  have hf' : DefinableMap E f' := by
    have hPull := dPull (P := fun z => z ∈ T) hT (Sum.inr : Fin n → Fin m ⊕ Fin n)
    refine dCongr (dAnd hf hPull) fun z => ?_
    constructor
    · rintro ⟨x, hx, hy⟩
      exact ⟨⟨⟨x.val, x.property.choose⟩, hx, hy⟩, hy.symm ▸ x.property.choose_spec⟩
    · rintro ⟨⟨x, hx, hy⟩, hT⟩
      exact ⟨⟨x.val, x.property, hy ▸ hT⟩, hx, hy⟩
  let g := fun y : Fin n → F =>
    Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic
      {x : Fin m → F | ∃ hx : x ∈ s', f' ⟨x, hx⟩ = y}
  have hInt : Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic s' =
      Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral n g :=
    (map_fiber_integral eulerPermutation ho hf').2
  have hyIn (i : Fin k) {y : Fin n → F} (hy : y ∈ P i) : g y = c i := by
    have he : {x : Fin m → F | ∃ hx : x ∈ s', f' ⟨x, hx⟩ = y} =
        {x : Fin m → F | ∃ hx : x ∈ s, f ⟨x, hx⟩ = y} := by
      ext x
      constructor
      · rintro ⟨hx, hxy⟩
        exact ⟨hx.choose, hxy⟩
      · rintro ⟨hx, hxy⟩
        have hx' : x ∈ s' := ⟨hx, hxy.symm ▸ mem_iUnion.mpr ⟨i, hy⟩⟩
        exact ⟨hx', hxy⟩
    exact (congrArg Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic he).trans (hc i y hy)
  have hyOut {y : Fin n → F} (hy : y ∉ T) : g y = 0 := by
    have he : {x : Fin m → F | ∃ hx : x ∈ s', f' ⟨x, hx⟩ = y} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨hx, hxy⟩ => hy (hxy ▸ hx.choose_spec)
    exact (congrArg Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic he).trans
      eulerCharacteristic_empty
  have he : (fun y => ∑ i, c i * eulerIndicator (P i) y) = g := by
    funext y
    by_cases hy : y ∈ T
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      rw [hyIn i hi, Finset.sum_eq_single i]
      · simp [eulerIndicator, hi]
      · intro j _ hji
        have hj : y ∉ P j := fun hj =>
          Set.disjoint_left.mp (hd (mem_univ _) (mem_univ _) hji) hj hi
        simp [eulerIndicator, hj]
      · simp
    · rw [hyOut hy]
      exact Finset.sum_eq_zero fun i _ => by
        have hi : y ∉ P i := fun h => hy (mem_iUnion.mpr ⟨i, h⟩)
        simp [eulerIndicator, hi]
  have hlevels (i : Fin k) : HasDefinableLevels E (fun y => c i * eulerIndicator (P i) y) := by
    have h := indicator_hasLevels (hP i)
    simpa only [zero_mul, add_zero] using levels_linear h h (c i) 0
  have hsum := (integral_sum ho Finset.univ _ (fun i _ => hlevels i)).2
  rw [he] at hsum
  change Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic s' = _
  rw [hInt, hsum]
  apply Finset.sum_congr rfl
  intro i _
  have h := indicator_hasLevels (hP i)
  simpa only [zero_mul, add_zero, Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic]
    using eulerIntegral_linear ho h h (c i) 0

end JointGeometry.GEO13
