import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.FreeModule.PID
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ConeDual
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Fans
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Dual.Basis

noncomputable section
namespace GeoVolumeTwo.ConeDual
open scoped TensorProduct
open Toric
universe u
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {L : Type*} [AddCommGroup L] {ι : Type*}

def Comb [Fintype ι] (v : ι → V) : Set V :=
  {x | ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ x = ∑ i, a i • v i}

structure ConeLaws (C : Set V) : Prop where
  zero : (0 : V) ∈ C
  add : ∀ {x y}, x ∈ C → y ∈ C → x + y ∈ C
  scale : ∀ {t : ℝ} {x}, 0 ≤ t → x ∈ C → t • x ∈ C

variable {C : Set V}

lemma ConeLaws.sum (h : ConeLaws C) (s : Finset ι) (f : ι → V)
    (hf : ∀ i ∈ s, f i ∈ C) : ∑ i ∈ s, f i ∈ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact h.add (hf _ (by simp)) (ih fun i hi => hf i (by simp [hi]))

lemma combCone [Fintype ι] (v : ι → V) : ConeLaws (Comb v) where
  zero := ⟨fun _ => 0, fun _ => le_rfl, by simp⟩
  add := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨fun i => a i + b i, fun i => add_nonneg (ha i) (hb i),
      by simp [add_smul, Finset.sum_add_distrib]⟩
  scale := by
    rintro t _ ht ⟨a,ha,rfl⟩
    exact ⟨fun i => t * a i, fun i => mul_nonneg ht (ha i),
      by simp [Finset.smul_sum, mul_smul]⟩

lemma combMem [Fintype ι] (v : ι → V) (i : ι) : v i ∈ Comb v := by
  classical
  exact ⟨fun j => if j = i then 1 else 0, fun j => by dsimp; split <;> simp, by simp⟩

lemma combSubset [Fintype ι] {v : ι → V} (h : ConeLaws C)
    (hv : ∀ i, v i ∈ C) : Comb v ⊆ C := by
  rintro _ ⟨a,ha,rfl⟩
  exact h.sum _ _ fun i _ => h.scale (ha i) (hv i)

lemma combInd [Fintype ι] {v : ι → V} {p : V → Prop}
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (scale : ∀ (t : ℝ) x, 0 ≤ t → p x → p (t • x))
    (gen : ∀ i, p (v i)) {x} (hx : x ∈ Comb v) : p x :=
  combSubset (C := {x | p x}) ⟨zero, fun {_ _} => add _ _, fun {_ _} => scale _ _⟩ gen hx

lemma finiteComb {e : L →ₗ[ℤ] V} {s : Set L} (hs : s.Finite) (h : ConeLaws C)
    (inc : ∀ l ∈ s, e l ∈ C)
    (gen : ∀ D : Set V, ConeLaws D → (∀ l ∈ s, e l ∈ D) → C ⊆ D) :
    ∃ r : ℕ, ∃ w : Fin r → L, C = Comb (e ∘ w) := by
  let _ := hs.fintype
  let f := (Fintype.equivFin s).symm
  refine ⟨_, fun i => (f i).val, Set.Subset.antisymm (gen _ (combCone _) ?_)
    (combSubset h fun i => inc _ (f i).property)⟩
  intro l hl
  obtain ⟨i,hi⟩ := f.surjective ⟨l,hl⟩
  simpa [hi, Function.comp_def] using combMem (fun j => e (f j).val) i

variable [Fintype ι]

/-- Split a combination into p from the nonnegative generators and n from the
negative ones. Bilinearity puts f(p)n - f(n)p in D. Adding f(p+n)p gives
f(p)(p+n), which we can rescale whenever the negative part is nonzero. -/
lemma clipAux (f : V →ₗ[ℝ] ℝ) (v : ι → V) (D : Set V) (hd : ConeLaws D)
    (pos : ∀ i, 0 ≤ f (v i) → v i ∈ D)
    (cross : ∀ i j, 0 ≤ f (v i) → f (v j) < 0 →
      f (v i) • v j - f (v j) • v i ∈ D)
    {x} (hx : x ∈ Comb v) (hx' : 0 ≤ f x) : x ∈ D := by
  let P := fun p : V => p ∈ D ∧ 0 ≤ f p ∧
    ∀ j, f (v j) < 0 → f p • v j - f (v j) • p ∈ D
  let Q := fun n : V => (n = 0 ∨ f n < 0) ∧
    ∀ p, P p → f p • n - f n • p ∈ D
  have p0 : P 0 := ⟨hd.zero, by simp, fun j _ => by simpa using hd.zero⟩
  have q0 : Q 0 := ⟨Or.inl rfl, fun p _ => by simpa using hd.zero⟩
  have splitx : ∃ p n, x = p+n ∧ P p ∧ Q n := by
    refine combInd (p := fun y => ∃ p n, y = p+n ∧ P p ∧ Q n)
      ⟨0,0,by simp,p0,q0⟩ ?_ ?_ ?_ hx
    · rintro _ _ ⟨p,n,rfl,hp,hn⟩ ⟨q,m,rfl,hq,hm⟩
      refine ⟨p+q,n+m,by abel, ⟨hd.add hp.1 hq.1, by simpa using add_nonneg hp.2.1 hq.2.1, ?_⟩, ?_, ?_⟩
      · intro j hj
        rw [map_add, add_smul, smul_add, add_sub_add_comm]
        exact hd.add (hp.2.2 j hj) (hq.2.2 j hj)
      · rcases hn.1 with rfl|h
        · simpa using hm.1
        rcases hm.1 with rfl|k
        · simp [h]
        exact Or.inr (by rw [map_add]; exact add_neg h k)
      · intro a ha
        rw [map_add, smul_add, add_smul, add_sub_add_comm]
        exact hd.add (hn.2 a ha) (hm.2 a ha)
    · rintro t _ ht ⟨p,n,rfl,hp,hn⟩
      rcases ht.eq_or_lt with h|h
      · subst t
        exact ⟨0,0,by simp,p0,q0⟩
      refine ⟨t • p,t • n,smul_add .., ⟨hd.scale ht hp.1, by
        simpa using mul_nonneg ht hp.2.1, ?_⟩, ?_, ?_⟩
      · intro j hj
        rw [map_smul, smul_eq_mul, mul_smul, smul_comm (f (v j)), ← smul_sub]
        exact hd.scale ht (hp.2.2 j hj)
      · rcases hn.1 with rfl|k
        · simp
        exact Or.inr (by simpa using mul_neg_of_pos_of_neg h k)
      · intro a ha
        rw [map_smul, smul_eq_mul, mul_smul, smul_comm (f a), ← smul_sub]
        exact hd.scale ht (hn.2 a ha)
    · intro i
      rcases le_or_gt 0 (f (v i)) with hi|hi
      · exact ⟨_,0,(add_zero _).symm,⟨pos i hi,hi,fun j => cross i j hi⟩,q0⟩
      exact ⟨0,_,(zero_add _).symm,p0,Or.inr hi,fun p hp => hp.2.2 i hi⟩
  obtain ⟨p,n,rfl,hp,hn⟩ := splitx
  rcases hn.1 with rfl|h
  · simpa using hp.1
  rw [map_add] at hx'
  have hfp : 0 < f p := by linarith
  have H := hd.add (hd.scale hx' hp.1) (hn.2 p hp)
  rw [show (f p + f n) • p + (f p • n - f n • p) = f p • (p+n) by
    rw [add_smul, smul_add]; abel] at H
  simpa [inv_smul_smul₀ hfp.ne'] using hd.scale (inv_nonneg.mpr hfp.le) H

def Generated (e : L →ₗ[ℤ] V) (C : Set V) : Prop :=
  ∃ r : ℕ, ∃ w : Fin r → L, C = Comb (e ∘ w)

lemma Generated.closed {e : L →ₗ[ℤ] V} (h : Generated e C) : ConeLaws C := by
  obtain ⟨r,w,rfl⟩ := h
  exact combCone _

/-- Cut by an integral halfspace. The new boundary generators are integral
linear combinations obtained by cross multiplication. -/
lemma Generated.clip {e : L →ₗ[ℤ] V} (h : Generated e C)
    (f : V →ₗ[ℝ] ℝ) (g : L → ℤ) (hg : ∀ l, f (e l) = g l) :
    Generated e {x ∈ C | 0 ≤ f x} := by
  classical
  obtain ⟨r,w,rfl⟩ := h
  let v := e ∘ w
  let S := {i | 0 ≤ f (v i)}
  let T := {i | f (v i) < 0}
  let b := fun z : Fin r × Fin r => g (w z.1) • w z.2 - g (w z.2) • w z.1
  have eb (i j) : e (b (i,j)) = f (v i) • v j - f (v j) • v i := by
    simp [b,v,hg,Int.cast_smul_eq_zsmul]
  have hc := combCone v
  apply finiteComb (e := e) (((Set.toFinite S).image w).union
    (((Set.toFinite S).prod (Set.toFinite T)).image b))
  · exact ⟨⟨hc.zero, by simp⟩, fun hx hy => ⟨hc.add hx.1 hy.1, by
      rw [map_add]; exact add_nonneg hx.2 hy.2⟩, fun ht hx => ⟨hc.scale ht hx.1, by
      rw [map_smul, smul_eq_mul]; exact mul_nonneg ht hx.2⟩⟩
  · rintro _ (⟨i,hi,rfl⟩|⟨⟨i,j⟩,⟨hi,hj⟩,rfl⟩)
    · exact ⟨combMem v i, hi⟩
    rw [eb]
    constructor
    · rw [sub_eq_add_neg, ← neg_smul]
      exact hc.add (hc.scale hi (combMem v j))
        (hc.scale (neg_nonneg.mpr (le_of_lt hj)) (combMem v i))
    · simp [mul_comm]
  · intro D hd hs x hx
    refine clipAux f v D hd (fun i hi => hs _ (Or.inl ⟨i,hi,rfl⟩)) ?_ hx.1 hx.2
    intro i j hi hj
    rw [← eb]
    exact hs _ (Or.inr ⟨(i,j),⟨hi,hj⟩,rfl⟩)

lemma generatedTop (e : L →ₗ[ℤ] V) (w : ι → L)
    (h : ∀ x : V, ∃ a : ι → ℝ, ∑ i, a i • e (w i) = x) :
    Generated e Set.univ := by
  apply finiteComb (e := e) ((Set.finite_range w).union (Set.finite_range fun i => -w i))
    ⟨Set.mem_univ _, fun _ _ => Set.mem_univ _, fun _ _ => Set.mem_univ _⟩
    (fun _ _ => Set.mem_univ _)
  intro D hd hi x _
  obtain ⟨a,rfl⟩ := h x
  apply hd.sum
  intro i _
  rcases le_total 0 (a i) with h|h
  · exact hd.scale h (hi _ (Or.inl ⟨i,rfl⟩))
  simpa using hd.scale (neg_nonneg.mpr h) (hi _ (Or.inr ⟨i,rfl⟩))

variable {N : Type u} [AddCommGroup N] {σ τ ρ : Set (RealSpace N)}

lemma dualTop (hl : IsLattice N) : Generated (extendCharacter N) Set.univ := by
  classical
  obtain ⟨hf,hr⟩ := hl
  let b := Module.Free.chooseBasis ℤ N
  let c := b.baseChange ℝ
  have he (i) : extendCharacter N (b.dualBasis i) = c.dualBasis i := by
    apply c.ext
    intro j
    rw [Module.Basis.dualBasis_apply_self]
    dsimp [c]
    rw [Module.Basis.baseChange_apply]
    change pairing (extendCharacter N (b.dualBasis i)) (toReal N (b j)) = _
    rw [pairing_lattice, Module.Basis.dualBasis_apply_self]
    split <;> simp
  apply generatedTop _ b.dualBasis
  intro x
  exact ⟨_, by simp_rw [he]; exact c.dualBasis.sum_repr x⟩

lemma dualFinite (hl : IsLattice N) {s : Set N} (hs : s.Finite) :
    Generated (extendCharacter N) {m | ∀ a ∈ s, 0 ≤ m (toReal N a)} := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using dualTop hl
  | @insert a s ha hs ih =>
    have ht := ih.clip (LinearMap.applyₗ (toReal N a)) (fun m => m a)
      (fun m => pairing_lattice m a)
    simpa [Set.ofPred_and, Set.inter_comm, and_comm] using ht

lemma combNonneg {v : ι → V} {f : V →ₗ[ℝ] ℝ} (h : ∀ i, 0 ≤ f (v i))
    {x} (hx : x ∈ Comb v) : 0 ≤ f x := by
  obtain ⟨a,ha,rfl⟩ := hx
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (h i)

lemma dualComb (v : ι → RealSpace N) :
    dualCone (Comb v) = {m | ∀ i, 0 ≤ m (v i)} := by
  ext m
  exact ⟨fun h i => h _ (combMem v i), fun h _ hx => combNonneg h hx⟩

theorem generators : ConeDualSpec.generators.{u} := by
  rintro N _ hl _ ⟨r,w,rfl⟩
  change Generated (extendCharacter N) (dualCone (Comb (toReal N ∘ w)))
  rw [dualComb]
  simpa [Set.forall_mem_range] using dualFinite hl (Set.finite_range w)


/-- When adjoining a ray a, subtract t times a to recover membership in the
old cone. The negative evaluations give lower bounds on t. Each upper
bound dominates their maximum by the boundary combination of the two forms. -/
lemma eliminate (v : ι → Module.Dual ℝ V) (x a : V)
    (h : ∀ m ∈ Comb v, 0 ≤ m a → 0 ≤ m x) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, 0 ≤ v i (x - t • a) := by
  classical
  let s := Finset.univ.filter (fun i => v i x < 0)
  by_cases hs : s.Nonempty
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s (fun i => v i x / v i a) hs
    have hjx := (Finset.mem_filter.mp hj).2
    have hja : v j a < 0 := lt_of_not_ge fun hn =>
      hjx.not_ge (h _ (combMem v j) hn)
    have ht := div_pos_of_neg_of_neg hjx hja
    refine ⟨_, ht.le, fun i => ?_⟩
    rw [map_sub, map_smul, smul_eq_mul, sub_nonneg]
    rcases le_or_gt 0 (v i a) with hi|hi
    · have hh := h _ ((combCone v).add ((combCone v).scale hi (combMem v j))
        ((combCone v).scale (neg_nonneg.mpr hja.le) (combMem v i))) (by
          simp [mul_comm])
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hh
      rw [div_mul_eq_mul_div, div_le_iff_of_neg hja]
      linarith
    · rcases le_or_gt 0 (v i x) with hx|hx
      · exact (mul_nonpos_of_nonneg_of_nonpos ht.le hi.le).trans hx
      exact (div_le_iff_of_neg hi).mp (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))
  refine ⟨0,le_rfl,fun i => ?_⟩
  simp only [zero_smul, sub_zero]
  exact le_of_not_gt fun hi => hs ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

lemma polarInd (hl : IsLattice N) (D : Set (RealSpace N)) (hd : ConeLaws D)
    {s : Set N} (hs : s.Finite) (hi : ∀ a ∈ s, toReal N a ∈ D)
    (x : RealSpace N) (hx : ∀ m : RealDual N, (∀ a ∈ s, 0 ≤ m (toReal N a)) → 0 ≤ m x) :
    x ∈ D := by
  induction s,hs using Set.Finite.induction_on generalizing x with
  | empty =>
    have hz : x = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff ℝ x).mp
      intro m
      exact le_antisymm (neg_nonneg.mp (hx (-m) (by simp))) (hx m (by simp))
    exact hz.symm ▸ hd.zero
  | @insert a s ha hs ih =>
    obtain ⟨r,w,hw⟩ := dualFinite hl hs
    let v := extendCharacter N ∘ w
    obtain ⟨t,ht,htx⟩ := eliminate v x (toReal N a) (by
      intro m hm hm'
      rw [← hw] at hm
      exact hx m (Set.forall_mem_insert.mpr ⟨hm',hm⟩))
    have hy := ih (fun i h => hi i (Set.mem_insert_of_mem _ h)) (x - t • toReal N a) (by
      intro m hm
      apply combNonneg (f := LinearMap.applyₗ (x - t • toReal N a)) (v := v) htx
      rw [← hw]
      exact hm)
    simpa using hd.add hy (hd.scale ht (hi a (Set.mem_insert _ _)))

theorem bidual : ConeDualSpec.bidual.{u} := by
  rintro N _ hl _ ⟨r,w,rfl⟩
  let v := toReal N ∘ w
  refine Set.Subset.antisymm ?_ (fun x hx m hm => hm x hx)
  intro x hx
  apply polarInd hl (Comb v) (combCone v) (Set.finite_range w) _ x
  · intro m hm
    apply hx m
    rw [show positiveSpan w = Comb v from rfl, dualComb]
    exact fun i => hm _ ⟨i,rfl⟩
  · rintro _ ⟨i,rfl⟩
    exact combMem v i

lemma zeroFace {e : L →ₗ[ℤ] V} (h : Generated e C) (f : V →ₗ[ℝ] ℝ)
    (hf : ∀ x ∈ C, 0 ≤ f x) : Generated e {x ∈ C | f x = 0} := by
  classical
  have hc := h.closed
  obtain ⟨r,w,rfl⟩ := h
  let v := e ∘ w
  let S := {i | f (v i) = 0}
  apply finiteComb (e := e) ((Set.toFinite S).image w)
  · exact ⟨⟨hc.zero, map_zero _⟩, fun hx hy => ⟨hc.add hx.1 hy.1, by
      rw [map_add,hx.2,hy.2,zero_add]⟩, fun ht hx => ⟨hc.scale ht hx.1, by
      rw [map_smul,hx.2,smul_zero]⟩⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact ⟨combMem v i,hi⟩
  · intro D hd hi x hx
    have he : 0 ≤ f x ∧ (f x = 0 → x ∈ D) := by
      refine combInd (v := v) (p := fun y => 0 ≤ f y ∧ (f y = 0 → y ∈ D))
        ⟨by simp,fun _ => hd.zero⟩ ?_ ?_ ?_ hx.1
      · rintro a b ⟨ha,h1⟩ ⟨hb,h2⟩
        rw [map_add]
        exact ⟨add_nonneg ha hb, fun h => hd.add (h1 (by linarith)) (h2 (by linarith))⟩
      · rintro t a ht ⟨ha,h1⟩
        rw [map_smul,smul_eq_mul]
        refine ⟨mul_nonneg ht ha,fun h => ?_⟩
        rcases mul_eq_zero.mp h with rfl|h
        · simpa using hd.zero
        exact hd.scale ht (h1 h)
      · exact fun i => ⟨hf _ (combMem v i), fun h => hi _ ⟨i,h,rfl⟩⟩
    exact he.2 hx.2

/-- The sum of all integral generators detects precisely those nonnegative
forms that vanish on the entire cone. -/
lemma sumPoint {e : L →ₗ[ℤ] V} (h : Generated e C) :
    ∃ l : L, e l ∈ C ∧ ∀ f : V →ₗ[ℝ] ℝ, (∀ x ∈ C, 0 ≤ f x) →
      (f (e l) = 0 ↔ ∀ x ∈ C, f x = 0) := by
  have hc := h.closed
  obtain ⟨r,w,rfl⟩ := h
  let v := e ∘ w
  refine ⟨∑ i, w i, ?_⟩
  rw [map_sum]
  have hm := hc.sum Finset.univ v (fun i _ => combMem v i)
  refine ⟨hm, fun f hf => ⟨fun hz x hx => ?_, fun h => h _ hm⟩⟩
  rw [map_sum] at hz
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => hf _ (combMem v i))).mp hz
  obtain ⟨a,ha,rfl⟩ := hx
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => by rw [map_smul,hh i hi,smul_zero]

lemma genDual (hl : IsLattice N) (hs : RationalPolyhedral σ) :
    Generated (extendCharacter N) (dualCone σ) := generators hl hs

lemma genPrimal (hs : RationalPolyhedral σ) : Generated (toReal N) σ := hs

lemma faceGen (hs : RationalPolyhedral σ) (ht : FaceOf τ σ) : RationalPolyhedral τ := by
  obtain ⟨f,hf,rfl⟩ := ht
  exact zeroFace (genPrimal hs) f hf

lemma faceSub (ht : FaceOf τ σ) : τ ⊆ σ := by
  obtain ⟨f,hf,rfl⟩ := ht
  exact fun _ hx => hx.1

lemma normalGen (hl : IsLattice N) (hs : RationalPolyhedral σ) (ht : FaceOf τ σ) :
    DualFaceOf (normalFace σ τ) σ ∧ Generated (extendCharacter N) (normalFace σ τ) := by
  obtain ⟨a,ha,h⟩ := sumPoint (genPrimal (faceGen hs ht))
  have he : normalFace σ τ = {m ∈ dualCone σ | m (toReal N a) = 0} := by
    ext m
    exact and_congr_right fun hm => (h m fun x hx => hm _ (faceSub ht hx)).symm
  rw [he]
  exact ⟨⟨_,fun m hm => hm _ (faceSub ht ha),rfl⟩,
    zeroFace (genDual hl hs) (LinearMap.applyₗ _) (fun m hm => hm _ (faceSub ht ha))⟩

lemma primalNormal (ht : FaceOf τ σ) : primalFace σ (normalFace σ τ) = τ := by
  refine Set.Subset.antisymm ?_ fun x hx => ⟨faceSub ht hx, fun m hm => hm.2 x hx⟩
  obtain ⟨f,hf,rfl⟩ := ht
  exact fun x hx => ⟨hx.1,hx.2 f ⟨hf, fun y hy => hy.2⟩⟩

lemma primalExpose {F : Set (RealDual N)} (hf : Generated (extendCharacter N) F)
    (hi : F ⊆ dualCone σ) :
    ∃ m ∈ F, primalFace σ F = {x ∈ σ | m x = 0} ∧ ∃ l, m = extendCharacter N l := by
  obtain ⟨l,hl,h⟩ := sumPoint hf
  refine ⟨_,hl,?_,l,rfl⟩
  ext x
  exact and_congr_right fun hx => (h (LinearMap.applyₗ x) fun m hm => hi hm x hx).symm

theorem expose : ConeDualSpec.expose.{u} := by
  intro N _ hl σ τ hs ht
  obtain ⟨_,hm,he,m,rfl⟩ := primalExpose (σ := σ) (normalGen hl hs ht).2 (fun _ h => h.1)
  rw [primalNormal ht] at he
  refine ⟨faceGen hs ht,m,hm.1,hm.2,fun x hx => lt_of_le_of_ne (hm.1 x hx.1) ?_⟩
  exact fun h => hx.2 (he.symm ▸ (show x ∈ {x ∈ σ | extendCharacter N m x = 0}
    from ⟨hx.1,h.symm⟩))

theorem correspondence : ConeDualSpec.correspondence.{u} := by
  intro N _ hl σ hs
  refine ⟨fun τ ht => ⟨(normalGen hl hs ht).1,primalNormal ht⟩,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hg := zeroFace (genDual hl hs) (LinearMap.applyₗ x) hx
    obtain ⟨m,hm,he,_⟩ := primalExpose (σ := σ) hg (fun _ h => h.1)
    rw [bidual hl hs] at hx
    refine ⟨⟨m,hm.1,he⟩,Set.Subset.antisymm ?_ ?_⟩
    · exact fun m h => ⟨h.1,h.2 x ⟨hx,fun n hn => hn.2⟩⟩
    · exact fun m h => ⟨h.1,fun y hy => hy.2 m h⟩
  · intro τ ρ ht hr
    refine ⟨fun h m hm => ⟨hm.1,fun x hx => hm.2 x (h hx)⟩,fun h x hx => ?_⟩
    rw [← primalNormal hr]
    exact ⟨faceSub ht hx,fun m hm => (h hm).2 x hx⟩

def differences (A B : Set V) : Set V := {x | ∃ a ∈ A, ∃ b ∈ B, x = a-b}

lemma diffClosed {A B : Set V} (ha : ConeLaws A) (hb : ConeLaws B) :
    ConeLaws (differences A B) where
  zero := ⟨0,ha.zero,0,hb.zero,by simp⟩
  add := by
    rintro _ _ ⟨a,h1,b,h2,rfl⟩ ⟨c,h3,d,h4,rfl⟩
    exact ⟨_,ha.add h1 h3,_,hb.add h2 h4,by abel⟩
  scale := by
    rintro t _ ht ⟨a,h1,b,h2,rfl⟩
    exact ⟨_,ha.scale ht h1,_,hb.scale ht h2,smul_sub ..⟩

lemma diffGen (hs : RationalPolyhedral σ) (hr : RationalPolyhedral ρ) :
    RationalPolyhedral (differences σ ρ) := by
  have ha := (genPrimal hs).closed
  have hb := (genPrimal hr).closed
  obtain ⟨r,w,rfl⟩ := hs
  obtain ⟨s,u,rfl⟩ := hr
  change Generated (toReal N) _
  apply finiteComb (e := toReal N)
    ((Set.finite_range w).union (Set.finite_range fun i => -u i)) (diffClosed ha hb)
  · rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨_,combMem (toReal N ∘ w) i,0,hb.zero,by simp⟩
    · exact ⟨0,ha.zero,_,combMem (toReal N ∘ u) i,by simp⟩
  · rintro D hd hi _ ⟨a,h1,b,h2,rfl⟩
    rw [sub_eq_add_neg]
    apply hd.add (combSubset (v := toReal N ∘ w) hd (fun i => hi _ (Or.inl ⟨i,rfl⟩)) h1)
    obtain ⟨c,hc,rfl⟩ := h2
    rw [← Finset.sum_neg_distrib]
    apply hd.sum
    intro i _
    simpa using hd.scale (hc i) (hi _ (Or.inr ⟨i,rfl⟩))

lemma faceAdd (ht : FaceOf τ σ) {x y} (hx : x ∈ σ) (hy : y ∈ σ) (h : x+y ∈ τ) :
    x ∈ τ := by
  obtain ⟨m,hm,rfl⟩ := ht
  have h0 : m (x+y) = 0 := h.2
  rw [map_add] at h0
  exact ⟨hx,le_antisymm (by unfold pairing; linarith [show 0 ≤ m y from hm y hy]) (hm x hx)⟩

lemma positiveModLines (hl : IsLattice N) (hs : RationalPolyhedral σ) :
    ∃ m ∈ chartMonoid σ, ∀ x ∈ σ, extendCharacter N m x = 0 → -x ∈ σ := by
  obtain ⟨m,hm,h⟩ := sumPoint (genDual hl hs)
  refine ⟨m,hm,fun x hx he => ?_⟩
  rw [← bidual hl hs]
  intro f hf
  have hz : f x = 0 := (h (LinearMap.applyₗ x) (fun g hg => hg x hx)).mp he _ hf
  simp [hz]

/-- The intersection face condition ensures the only points of either cone
that become lineality in the difference cone are on the common face. -/
theorem separator : ConeDualSpec.separator.{u} := by
  intro N _ hl σ ρ hs hr ht hu
  have ha := (genPrimal hs.1).closed
  have hb := (genPrimal hr.1).closed
  obtain ⟨m,hm,h⟩ := positiveModLines hl (diffGen hs.1 hr.1)
  let f := extendCharacter N m
  have hp (x) (hx : x ∈ σ) : x ∈ differences σ ρ := ⟨x,hx,0,hb.zero,by simp⟩
  have hn (x) (hx : x ∈ ρ) : -x ∈ differences σ ρ := ⟨0,ha.zero,x,hx,by simp⟩
  have h1 (x) (hx : x ∈ σ) : 0 ≤ f x := hm x (hp x hx)
  have h2 (x) (hx : x ∈ ρ) : f x ≤ 0 := by
    have : 0 ≤ f (-x) := hm _ (hn x hx)
    simpa using this
  refine ⟨m,fun x hx => le_antisymm (h2 x hx.2) (h1 x hx.1),?_,?_⟩
  · intro x hx
    apply lt_of_le_of_ne (h1 x hx.1)
    intro he
    obtain ⟨a,ha',b,hb',heq⟩ := h x (hp x hx.1) he.symm
    have he' : x+a = b := by rw [← sub_eq_zero]; rw [add_sub_assoc,← heq]; simp
    exact hx.2 (faceAdd ht hx.1 ha' ⟨ha.add hx.1 ha',he'.symm ▸ hb'⟩).2
  · intro x hx
    apply lt_of_le_of_ne (h2 x hx.1)
    intro he
    obtain ⟨a,ha',b,hb',heq⟩ := h _ (hn x hx.1) (by rw [map_neg,he,neg_zero])
    rw [neg_neg] at heq
    have he' := sub_eq_iff_eq_add.mp heq.symm
    exact hx.2 (faceAdd hu hx.1 hb' ⟨he' ▸ ha',hb.add hx.1 hb'⟩).1

lemma quotientLattice (hl : IsLattice N) (τ : Set (RealSpace N)) :
    IsLattice (N ⧸ spanLattice τ) := by
  obtain ⟨hf,hr⟩ := hl
  have ht : Module.IsTorsionFree ℤ (N ⧸ spanLattice τ) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r x hx
    obtain ⟨a,rfl⟩ := (spanLattice τ).mkQ_surjective x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    by_cases h : r = 0
    · exact Or.inl h
    right
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change toReal N a ∈ Submodule.span ℝ τ
    change toReal N (r • a) ∈ Submodule.span ℝ τ at hx
    rw [map_smul, ← Int.cast_smul_eq_zsmul ℝ] at hx
    have hn : (r : ℝ) ≠ 0 := by exact_mod_cast h
    simpa [inv_smul_smul₀ hn] using (Submodule.span ℝ τ).smul_mem (r : ℝ)⁻¹ hx
  exact ⟨inferInstance,inferInstance⟩

abbrev proj (τ : Set (RealSpace N)) := realMap (spanLattice τ).mkQ

lemma projKer (ht : RationalPolyhedral τ) :
    LinearMap.ker (proj τ) = Submodule.span ℝ τ := by
  apply le_antisymm
  · intro x hx
    change x ∈ LinearMap.ker (LinearMap.lTensor ℝ (spanLattice τ).mkQ) at hx
    rw [lTensor_mkQ] at hx
    obtain ⟨z,rfl⟩ := hx
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul r a =>
      have ha : toReal N a.val ∈ Submodule.span ℝ τ := a.property
      have hm := (Submodule.span ℝ τ).smul_mem r ha
      change r • ((1 : ℝ) ⊗ₜ[ℤ] a.val) ∈ Submodule.span ℝ τ at hm
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one] at hm
      exact hm
  · apply Submodule.span_le.mpr
    obtain ⟨r,w,he⟩ := ht
    have hi (i) : w i ∈ spanLattice τ := by
      change toReal N (w i) ∈ Submodule.span ℝ τ
      apply Submodule.subset_span
      rw [he]
      exact combMem (toReal N ∘ w) i
    intro x hx
    rw [he] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul]
    change _ • toReal _ ((spanLattice τ).mkQ (w i)) = _
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr (hi i),map_zero,smul_zero]

lemma spanDiff (h : ConeLaws C) {x : V} (hx : x ∈ Submodule.span ℝ C) :
    x ∈ differences C C := by
  have hd := diffClosed h h
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨_,hy,0,h.zero,by simp⟩
  | zero => exact hd.zero
  | add _ _ _ _ h1 h2 => exact hd.add h1 h2
  | smul t y _ hy =>
    rcases le_total 0 t with ht|ht
    · exact hd.scale ht hy
    obtain ⟨a,ha,b,hb,rfl⟩ := hy
    exact ⟨_,h.scale (neg_nonneg.mpr ht) hb,_,h.scale (neg_nonneg.mpr ht) ha,
      by rw [smul_sub,neg_smul,neg_smul]; abel⟩

lemma projZero (ht : RationalPolyhedral τ) {x} (hx : x ∈ τ) : proj τ x = 0 := by
  rw [← LinearMap.mem_ker,projKer ht]
  exact Submodule.subset_span hx

/-- An equality in the quotient lifts after adding a point of the face
on each side, since the span consists of differences of face points. -/
lemma projLift (ht : RationalPolyhedral τ) {x y} (h : proj τ x = proj τ y) :
    ∃ a ∈ τ, ∃ b ∈ τ, x+a = y+b := by
  have he : x-y ∈ Submodule.span ℝ τ := by
    rw [← projKer ht,LinearMap.mem_ker,map_sub,h,sub_self]
  obtain ⟨a,ha,b,hb,h'⟩ := spanDiff (genPrimal ht).closed he
  exact ⟨b,hb,a,ha,by rw [← sub_eq_zero,show x+b-(y+a) = x-y-(a-b) by abel,h',sub_self]⟩

lemma imageRat {P : Type*} [AddCommGroup P] (f : N →ₗ[ℤ] P)
    (hs : RationalPolyhedral σ) : RationalPolyhedral (realMap f '' σ) := by
  obtain ⟨r,w,rfl⟩ := hs
  refine ⟨r,f ∘ w,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨a,ha,by rw [map_sum]; simp only [map_smul]; rfl⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,by rw [map_sum]; simp only [map_smul]; rfl⟩

lemma projFace (ht : RationalPolyhedral τ) (hi : τ ⊆ ρ) (hr : FaceOf ρ σ) :
    FaceOf (proj τ '' ρ) (proj τ '' σ) := by
  obtain ⟨f,hf,rfl⟩ := hr
  have hk : LinearMap.ker (proj τ) ≤ LinearMap.ker f := by
    rw [projKer ht]
    exact Submodule.span_le.mpr fun x hx => (hi hx).2
  have hs : Function.Surjective (proj τ) :=
    LinearMap.lTensor_surjective ℝ (spanLattice τ).mkQ_surjective
  obtain ⟨g,hg⟩ := (proj τ).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have he (x) : (f.comp g) (proj τ x) = f x := by
    rw [← sub_eq_zero,LinearMap.comp_apply,← map_sub]
    apply hk
    rw [LinearMap.mem_ker,map_sub,← LinearMap.comp_apply,hg,LinearMap.id_apply,sub_self]
  refine ⟨f.comp g,?_,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [pairing,he]
    exact hf _ hx
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx.1,rfl⟩,(he x).trans hx.2⟩
  · rintro _ ⟨⟨x,hx,rfl⟩,hz⟩
    exact ⟨x,⟨hx,(he x).symm.trans hz⟩,rfl⟩

lemma selfFace (σ : Set (RealSpace N)) : FaceOf σ σ :=
  ⟨0,fun _ _ => le_rfl,Set.ext fun _ => ⟨fun h => ⟨h,rfl⟩,fun h => h.1⟩⟩

theorem starFan : ConeDualSpec.starFan.{u} := by
  rintro N _ Δ ⟨hl,⟨hf,hc,hface,hinter⟩,_⟩ τ ht
  have hτ := (hc τ ht).1
  have ct := (genPrimal hτ).closed
  have inter (σ ρ) (hs : σ ∈ Δ) (hr : ρ ∈ Δ) (hi : τ ⊆ σ) (hj : τ ⊆ ρ) :
      proj τ '' σ ∩ proj τ '' ρ = proj τ '' (σ ∩ ρ) := by
    refine Set.Subset.antisymm ?_ (fun _ ⟨x,hx,h⟩ =>
      ⟨⟨x,hx.1,h⟩,⟨x,hx.2,h⟩⟩)
    rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
    obtain ⟨a,ha,b,hb,hab⟩ := projLift hτ he.symm
    refine ⟨x+a,⟨(genPrimal (hc σ hs).1).closed.add hx (hi ha),?_⟩,?_⟩
    · rw [hab]
      exact (genPrimal (hc ρ hr).1).closed.add hy (hj hb)
    rw [map_add,projZero hτ ha,add_zero]
  refine ⟨⟨quotientLattice hl τ,⟨?_,?_,?_,?_⟩,?_⟩,projKer hτ⟩
  · exact (hf.image (fun σ => proj τ '' σ)).subset
      fun _ ⟨σ,hs,_,he⟩ => ⟨σ,hs,he.symm⟩
  · rintro _ ⟨σ,hs,hfτ,rfl⟩
    have cs := (genPrimal (hc σ hs).1).closed
    refine ⟨imageRat _ (hc σ hs).1,?_⟩
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    obtain ⟨a,ha,b,hb,hab⟩ := projLift hτ (x := x+y) (y := 0) (by
      rw [map_add,he,add_neg_cancel,map_zero])
    rw [zero_add] at hab
    have hm : x+y+a ∈ τ := hab.symm ▸ hb
    exact projZero hτ (faceAdd hfτ hx hy
      (faceAdd hfτ (cs.add hx hy) (faceSub hfτ ha) hm))
  · rintro _ ⟨σ,hs,hfτ,rfl⟩ _ ⟨m,hm,rfl⟩
    let ρ := {x ∈ σ | m (proj τ x) = 0}
    have hr : FaceOf ρ σ := ⟨m.comp (proj τ),fun x hx => hm _ ⟨x,hx,rfl⟩,rfl⟩
    have hi : τ ⊆ ρ := fun x hx =>
      ⟨faceSub hfτ hx,by rw [projZero hτ hx,map_zero]⟩
    have hd := hface σ hs ρ hr
    refine ⟨ρ,hd,?_,Set.Subset.antisymm ?_ ?_⟩
    · simpa [Set.inter_eq_left.mpr hi] using (hinter τ ht ρ hd).2
    · rintro _ ⟨⟨x,hx,rfl⟩,hz⟩
      exact ⟨x,⟨hx,hz⟩,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx.1,rfl⟩,hx.2⟩
  · rintro _ ⟨σ,hs,hts,rfl⟩ _ ⟨ρ,hr,htr,rfl⟩
    have hi := Set.subset_inter (faceSub hts) (faceSub htr)
    rw [inter σ ρ hs hr (faceSub hts) (faceSub htr)]
    exact ⟨projFace hτ hi (hinter σ hs ρ hr).1,projFace hτ hi (hinter σ hs ρ hr).2⟩
  · refine ⟨τ,ht,selfFace τ,Set.Subset.antisymm ?_ ?_⟩
    · rintro x rfl
      exact ⟨0,ct.zero,map_zero _⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact projZero hτ hx

open Filter Topology
lemma ratApprox {I : Type*} (x : I → ℝ) {p : (I → ℝ) → Prop}
    (h : ∀ᶠ y in 𝓝 x, p y) : ∃ q : I → ℚ, p (fun i => q i) := by
  have hd : DenseRange (fun q : I → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (f := fun _ => ((↑) : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  obtain ⟨_,⟨q,rfl⟩,hq⟩ := ((mem_closure_iff_frequently.mp (hd x)).and_eventually h).exists
  exact ⟨q,hq⟩

/-- Approximate the values of the identity on a rational basis of the reals.
Each evaluation depends on finitely many coordinates, so finitely many
strict signs persist in an open neighborhood of the identity. -/
lemma positiveProjection {s : Set ℝ} (hs : s.Finite) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, 0 < f 1 ∧ ∀ x ∈ s, 0 < x → 0 < f x := by
  let I := Module.Free.ChooseBasisIndex ℚ ℝ
  let b : Module.Basis I ℚ ℝ := Module.Free.chooseBasis ℚ ℝ
  have hh : ∀ᶠ y : I → ℝ in 𝓝 (⇑b), ∀ x ∈ insert 1 s, 0 < x →
      0 < b.constr ℚ y x := by
    rw [eventually_all_finite (hs.insert 1)]
    intro x _
    by_cases hx : 0 < x
    · have hc : Continuous (fun y : I → ℝ => b.constr ℚ y x) := by
        simp only [Module.Basis.constr_apply,Finsupp.sum]
        simp only [Rat.smul_def]
        exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
      have he : b.constr ℚ (⇑b) x = x := by
        rw [Module.Basis.constr_apply]
        exact b.linearCombination_repr x
      exact (hc.continuousAt.eventually (lt_mem_nhds (he.symm ▸ hx : 0 < b.constr ℚ (⇑b) x))).mono
        fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hx h).elim
  obtain ⟨q,hq⟩ := ratApprox _ hh
  let f : ℝ →ₗ[ℚ] ℚ := b.constr ℚ q
  have he (x) : (f x : ℝ) = b.constr ℚ (fun i => (q i : ℝ)) x := by
    simp [f,Module.Basis.constr_apply,Finsupp.sum,Rat.smul_def]
  have hp (x) (hx : x ∈ insert 1 s) (h : 0 < x) : 0 < f x := by
    rw [← Rat.cast_pos (K := ℝ),he]
    exact hq x hx h
  exact ⟨f,hp 1 (by simp) one_pos,fun x hx => hp x (Set.mem_insert_of_mem _ hx)⟩

theorem feasibility : ConeDualSpec.feasibility := by
  intro n r A b x
  let v := fun i => (∑ j, (A i j : ℝ) * x j) - (b i : ℝ)
  obtain ⟨f,h1,hf⟩ := positiveProjection ((Set.finite_range v).union
    (Set.finite_range fun i => -v i))
  refine ⟨fun j => f (x j) / f 1,fun i => ?_⟩
  have he : f (v i) = (∑ j, A i j * f (x j)) - b i * f 1 := by
    have hm (q : ℚ) (z : ℝ) : f ((q : ℝ) * z) = q * f z := by
      simpa [Rat.smul_def] using f.map_smul q z
    simp only [v,map_sub,map_sum,hm]
    rw [← hm,mul_one]
  have hs : (f (v i) ≤ 0 ↔ v i ≤ 0) ∧ (0 ≤ f (v i) ↔ 0 ≤ v i) := by
    rcases lt_trichotomy 0 (v i) with h|h|h
    · have hp := hf _ (Or.inl ⟨i,rfl⟩) h
      simp [h.le,h.not_ge,hp.le,hp.not_ge]
    · rw [← h,map_zero]
      simp
    · have hn : f (v i) < 0 := by
        simpa using hf _ (Or.inr ⟨i,rfl⟩) (neg_pos.mpr h)
      simp [h.le,h.not_ge,hn.le,hn.not_ge]
  rw [he] at hs
  simp only [v,sub_nonpos,sub_nonneg] at hs
  simp only [div_eq_mul_inv,← mul_assoc,← Finset.sum_mul,ge_iff_le]
  rw [← div_eq_mul_inv,div_le_iff₀ h1,le_div_iff₀ h1]
  exact hs

lemma inequalities (hl : IsLattice N) (hs : RationalPolyhedral σ) :
    ∃ S : Finset (Character N), ∀ x, x ∈ σ ↔ ∀ m ∈ S, 0 ≤ extendCharacter N m x := by
  classical
  obtain ⟨r,w,he⟩ := genDual hl hs
  refine ⟨Finset.univ.image w, fun x => ⟨?_,?_⟩⟩
  · intro hx m hm
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    have hi := combMem (extendCharacter N ∘ w) i
    rw [← he] at hi
    exact hi x hx
  · intro hx
    rw [← bidual hl hs]
    intro f hf
    rw [he] at hf
    exact combNonneg (f := LinearMap.applyₗ x)
      (fun i => hx _ (Finset.mem_image_of_mem w (Finset.mem_univ i))) hf

/-- A witness y violating one indispensable inequality gives a complement
to the span of its face. Every generator can be moved into the face along y. -/
lemma facetDim [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] ℝ)
    (y : V) (hy : y ∈ Submodule.span ℝ C) (hneg : f y < 0)
    (h : ∀ x ∈ C, ∃ t : ℝ, x + t • y ∈ C ∧ f (x + t • y) = 0) :
    Module.finrank ℝ (Submodule.span ℝ {x ∈ C | f x = 0}) + 1 =
      Module.finrank ℝ (Submodule.span ℝ C) := by
  let U := Submodule.span ℝ {x ∈ C | f x = 0}
  let W := Submodule.span ℝ ({y} : Set V)
  have hk : U ≤ LinearMap.ker f := Submodule.span_le.mpr fun _ hx => hx.2
  have hd : Disjoint U W := Submodule.disjoint_span_singleton.mpr fun hm =>
    (hneg.ne (LinearMap.mem_ker.mp (hk hm))).elim
  have he : U ⊔ W = Submodule.span ℝ C := by
    refine le_antisymm (sup_le (Submodule.span_mono fun _ hx => hx.1)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy))) (Submodule.span_le.mpr ?_)
    intro x hx
    obtain ⟨t,ht⟩ := h x hx
    have h1 : x + t • y ∈ U ⊔ W := Submodule.mem_sup_left (Submodule.subset_span ht)
    have h2 : t • y ∈ U ⊔ W := Submodule.mem_sup_right
      (W.smul_mem _ (Submodule.subset_span (Set.mem_singleton y)))
    simpa using (U ⊔ W).sub_mem h1 h2
  have hn : y ≠ 0 := fun h0 => hneg.ne (h0.symm ▸ map_zero f)
  have H := U.finrank_sup_add_finrank_inf_eq W
  rw [he,hd.eq_bot,finrank_span_singleton hn] at H
  simpa [U] using H.symm

theorem facets : ConeDualSpec.facets.{u} := by
  classical
  intro N _ hl σ hs
  obtain ⟨S,hS⟩ := inequalities hl hs
  obtain ⟨hf,hr⟩ := hl
  have : FiniteDimensional ℝ (RealSpace N) := Module.Finite.of_basis ((Module.Free.chooseBasis ℤ N).baseChange ℝ)
  let P := fun T : Finset (Character N) => ∀ x ∈ Submodule.span ℝ σ,
    (∀ m ∈ T, 0 ≤ extendCharacter N m x) → x ∈ σ
  have hp : S ∈ S.powerset.filter P :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),fun x _ => (hS x).mpr⟩
  obtain ⟨T,hT,hmin⟩ := Finset.exists_min_image _ Finset.card ⟨_,hp⟩
  obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hT
  have hi' := Finset.mem_powerset.mp hi
  refine ⟨T,?_,Set.ext fun x => ⟨fun hx => ⟨Submodule.subset_span hx,
    fun m hm => (hS x).mp hx m (hi' hm)⟩,fun hx => ht x hx.1 hx.2⟩⟩
  intro m hm
  have hn : ¬ P (T.erase m) := fun h =>
    (Finset.card_erase_lt_of_mem hm).not_ge (hmin _ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hi'),h⟩))
  unfold P at hn
  push Not at hn
  obtain ⟨y,hy,hy',hy''⟩ := hn
  let f := extendCharacter N m
  have hneg : f y < 0 := by
    apply lt_of_not_ge
    intro h
    apply hy'' (ht y hy ?_)
    intro k hk
    by_cases he : k = m
    · subst k; exact h
    exact hy' k (Finset.mem_erase.mpr ⟨he,hk⟩)
  refine ⟨⟨f,fun x hx => (hS x).mp hx m (hi' hm),rfl⟩,facetDim f y hy hneg ?_⟩
  intro x hx
  let t := -f x / f y
  have ht0 : 0 ≤ t := div_nonneg_of_nonpos (neg_nonpos.mpr ((hS x).mp hx m (hi' hm))) hneg.le
  have he : f (x + t • y) = 0 := by
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hneg.ne,add_neg_cancel]
  refine ⟨t,ht _ (Submodule.add_mem _ (Submodule.subset_span hx)
    (Submodule.smul_mem _ _ hy)) ?_,he⟩
  intro k hk
  by_cases he' : k = m
  · subst k; exact he.ge
  rw [map_add,map_smul,smul_eq_mul]
  exact add_nonneg ((hS x).mp hx k (hi' hk))
    (mul_nonneg ht0 (hy' k (Finset.mem_erase.mpr ⟨he',hk⟩)))


lemma ratPointSum (w : ι → N) (q : ι → ℚ) :
    RationalPoint (∑ i, (q i : ℝ) • toReal N (w i)) := by
  classical
  let d := fun i => (q i).den
  let e := fun i => ∏ j ∈ Finset.univ.erase i, d j
  refine ⟨∏ i, d i,Finset.prod_pos fun i _ => (q i).den_pos,
    ∑ i, e i • ((q i).num • w i),?_⟩
  rw [Finset.smul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.prod_erase_mul _ d hi,mul_smul,map_nsmul,map_zsmul]
  apply congrArg (fun z : RealSpace N => e i • z)
  have hd : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).den_pos.ne'
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,Rat.cast_def,mul_div_cancel₀ _ hd,
    Int.cast_smul_eq_zsmul]

lemma positiveApprox (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {p : (ι → ℝ) → Prop}
    (hp : ∀ᶠ y in 𝓝 a, p y) :
    ∃ q : ι → ℚ, (∀ i, 0 < (q i : ℝ)) ∧ p (fun i => q i) := by
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hp
  let f := fun t : ℝ => fun i => a i + t
  have hc : Continuous f := continuous_pi fun i => continuous_const.add continuous_id
  have hf : f 0 ∈ U := by simpa [f] using hu
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ U :=
    (hc.continuousAt.eventually (ho.mem_nhds hf)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht'⟩ := (he.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin)).exists
  have hpos : ∀ᶠ y in 𝓝 (f t), ∀ i, 0 < y i := by
    rw [eventually_all]
    intro i
    exact (continuous_apply i).continuousAt.eventually
      (lt_mem_nhds (add_pos_of_nonneg_of_pos (ha i) ht'))
  exact ratApprox (f t) (hpos.and (Eventually.mono (ho.mem_nhds ht) fun _ hy => hU hy))

/-- On the affine span, inequalities active at x are identically zero by
hypothesis. The finitely many remaining strict inequalities persist locally. -/
lemma relintOfZero (hl : IsLattice N) (hs : RationalPolyhedral σ) {x}
    (hx : x ∈ σ) (h : ∀ f ∈ dualCone σ, f x = 0 → ∀ y ∈ σ, f y = 0) :
    x ∈ relint σ := by
  let _ := moduleTopology ℝ (RealSpace N)
  obtain ⟨S,hS⟩ := inequalities hl hs
  let a : affineSpan ℝ σ := ⟨x,subset_affineSpan ℝ σ hx⟩
  apply mem_intrinsicInterior.mpr
  refine ⟨a,mem_interior_iff_mem_nhds.mpr ?_,rfl⟩
  suffices hh : ∀ᶠ y in 𝓝 a, ∀ m ∈ (↑S : Set (Character N)), 0 ≤ extendCharacter N m y.val from
    hh.mono fun y hy => (hS y.val).mpr hy
  rw [eventually_all_finite S.finite_toSet]
  intro m hm
  let f := extendCharacter N m
  have hf : f ∈ dualCone σ := fun y hy => (hS y).mp hy m hm
  rcases (show 0 ≤ f x from hf x hx).eq_or_lt with hz|hp
  · have hi : affineSpan ℝ σ ≤ (LinearMap.ker f).toAffineSubspace :=
      affineSpan_le.mpr (fun y hy => h f hf hz.symm y hy)
    exact Eventually.of_forall fun y => (show f y.val = 0 from hi y.property).ge
  · have hc := (IsModuleTopology.continuous_of_linearMap f).comp
      (continuous_subtype_val (p := fun y => y ∈ affineSpan ℝ σ))
    exact (hc.continuousAt.eventually (lt_mem_nhds (show 0 < f a.val from hp))).mono
      fun _ hy => le_of_lt hy

theorem density : ConeDualSpec.density.{u} := by
  rintro N _ hl _ ⟨r,w,rfl⟩
  let _ := moduleTopology ℝ (RealSpace N)
  have : ContinuousAdd (RealSpace N) := ModuleTopology.continuousAdd ℝ _
  have : ContinuousSMul ℝ (RealSpace N) := ModuleTopology.continuousSMul ℝ _
  let v := toReal N ∘ w
  let F := fun a : Fin r → ℝ => ∑ i, a i • v i
  have hc : Continuous F := continuous_finsetSum _ fun i _ =>
    (show Continuous (fun a : Fin r → ℝ => a i) from continuous_apply i).smul (continuous_const (y := v i))
  rintro _ ⟨a,ha,rfl⟩
  rw [mem_closure_iff]
  intro U ho hu
  obtain ⟨q,hq,hU⟩ := positiveApprox a ha (hc.continuousAt.eventually
    (ho.mem_nhds (show F a ∈ U from hu)))
  let c := fun i => (q i : ℝ)
  refine ⟨F c,hU,?_,ratPointSum w q⟩
  apply relintOfZero hl ⟨r,w,rfl⟩ ⟨c,fun i => (hq i).le,rfl⟩
  intro f hf hz y hy
  have hn (i) : 0 ≤ f (v i) := hf _ (combMem v i)
  change f (∑ i, c i • v i) = 0 at hz
  simp only [map_sum,map_smul,smul_eq_mul] at hz
  have he (i) : f (v i) = 0 := (mul_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hq j).le (hn j))).mp
      hz i (Finset.mem_univ i))).resolve_left (hq i).ne'
  change y ∈ Comb v at hy
  obtain ⟨b,hb,rfl⟩ := hy
  simp [he]

end GeoVolumeTwo.ConeDual
