import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Concatenation
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.List.OfFn

open scoped BigOperators Finset

namespace LocalUniformity.Concatenation

open private parityConj select rectangle rectangle_pow_le rectangle_diagonal_nonneg
  norm_eq_re_of_real_nonneg norm_expect_mul_star_sq_le expect_sq_norm_cast from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

noncomputable section

/- Cubical products on an arbitrary finite type of coordinates. -/

private def corners {V G : Type*} [Fintype V] [AddCommGroup G]
    (f : Finset V → G → ℂ) (h : V → G) (x : G) : ℂ :=
  ∏ w, parityConj w (f w (x + ∑ i ∈ w, h i))

private def derivative {V G : Type*} [Fintype V] [AddCommGroup G]
    (h : V → G) (f : G → ℂ) : G → ℂ := fun x => corners (fun _ => f) h x

private def omitted {V G : Type*} [Fintype V] [AddCommGroup G]
    (h : V → G) (f : G → ℂ) (x : G) : ℂ := by
  classical
  exact ∏ w ∈ (Finset.univ : Finset (Finset V)).erase ∅,
    parityConj w (f (x + ∑ i ∈ w, h i))

private theorem derivative_origin {V G : Type*} [Fintype V] [AddCommGroup G]
    (h : V → G) (f : G → ℂ) (x : G) :
    derivative h f x = f x * omitted h f x := by
  classical
  unfold derivative corners omitted
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : Finset V))]
  simp [parityConj]

private theorem norm_parityConj {V : Type*} (w : Finset V) (z : ℂ) :
    ‖parityConj w z‖ = ‖z‖ := by
  dsimp [parityConj]
  split <;> simp

private theorem norm_corners_le {V G : Type*} [Fintype V] [AddCommGroup G]
    (f : Finset V → G → ℂ) (h : V → G) (x : G)
    (hf : ∀ w y, ‖f w y‖ ≤ 1) : ‖corners f h x‖ ≤ 1 := by
  simp only [corners, norm_prod, norm_parityConj]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun w _ => hf w _)

private theorem parityConj_mul {V : Type*} (w : Finset V) (z y : ℂ) :
    parityConj w (z * y) = parityConj w z * parityConj w y := by
  unfold parityConj
  split <;> simp

private theorem parityConj_star {V : Type*} (w : Finset V) (z : ℂ) :
    parityConj w (star z) = star (parityConj w z) := by
  unfold parityConj
  split <;> rfl

private theorem derivative_mul {V G : Type*} [Fintype V] [AddCommGroup G]
    (h : V → G) (f g : G → ℂ) (x : G) :
    derivative h (fun y => f y * g y) x = derivative h f x * derivative h g x := by
  simp only [derivative, corners, parityConj_mul, Finset.prod_mul_distrib]

private theorem derivative_star {V G : Type*} [Fintype V] [AddCommGroup G]
    (h : V → G) (f : G → ℂ) (x : G) :
    derivative h (fun y => star (f y)) x = star (derivative h f x) := by
  simp only [derivative, corners, parityConj_star, star_prod]

private theorem derivative_translate {V G : Type*} [Fintype V] [AddCommGroup G]
    (h : V → G) (f : G → ℂ) (a x : G) :
    derivative h (fun y => f (y + a)) x = derivative h f (x + a) := by
  unfold derivative corners
  apply Finset.prod_congr rfl
  intro w _
  rw [add_right_comm]

private theorem parityConj_sum {V W : Type*} (s : Finset V) (t : Finset W) (z : ℂ) :
    parityConj (s.disjSum t) z = parityConj s (parityConj t z) := by
  simp only [parityConj, Finset.card_disjSum, Nat.even_add]
  by_cases hs : Even s.card <;> by_cases ht : Even t.card <;> simp [hs, ht]

private theorem derivative_sum {V W G : Type*} [Fintype V] [Fintype W] [AddCommGroup G]
    (h : V → G) (k : W → G) (f : G → ℂ) (x : G) :
    derivative (Sum.elim h k) f x = derivative h (derivative k f) x := by
  classical
  unfold derivative corners
  simp only [show ∀ (w : Finset V) (y : G),
    parityConj w (∏ t : Finset W, parityConj t (f (y + ∑ i ∈ t, k i))) =
    ∏ t : Finset W, parityConj w (parityConj t (f (y + ∑ i ∈ t, k i))) by
      intro w y
      unfold parityConj
      split <;> simp]
  rw [← Fintype.prod_prod_type (f := fun p : Finset V × Finset W =>
    parityConj p.1 (parityConj p.2 (f (x + ∑ i ∈ p.1, h i + ∑ i ∈ p.2, k i))))]
  apply Fintype.prod_equiv Finset.sumEquiv.toEquiv
  intro w
  obtain ⟨⟨s,t⟩, rfl⟩ := Finset.sumEquiv.symm.surjective w
  simp [parityConj_sum, Finset.sum_disjSum, add_assoc]

private def delta {G : Type*} [AddCommGroup G] (h : G) (f : G → ℂ) (x : G) : ℂ :=
  f x * star (f (x + h))

private theorem derivative_unit {G : Type*} [AddCommGroup G]
    (h : Unit → G) (f : G → ℂ) (x : G) :
    derivative h f x = delta (h ()) f x := by
  classical
  have hu : (Finset.univ : Finset (Finset Unit)) = {∅, {()}} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hs : () ∈ s
    · right
      ext u
      cases u
      simp [hs]
    · left
      ext u
      cases u
      simp [hs]
  simp [derivative, corners, hu, delta, parityConj, Finset.prod_insert]

private theorem derivative_sum_unit {V G : Type*} [Fintype V] [AddCommGroup G]
    (h : V → G) (v : G) (f : G → ℂ) (x : G) :
    derivative (Sum.elim h (fun _ : Unit => v)) f x = derivative h (delta v f) x := by
  rw [derivative_sum]
  congr 1
  funext y
  exact derivative_unit _ _ _

private theorem expect_pow_le {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    (𝔼 i, f i) ^ n ≤ 𝔼 i, f i ^ n := by
  classical
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hw : ∑ i : I, (Fintype.card I : ℝ)⁻¹ = 1 := by simp [hc]
  simp only [div_eq_mul_inv, mul_comm _ ((Fintype.card I : ℝ)⁻¹), Finset.mul_sum]
  exact (convexOn_pow n : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x => x ^ n)).map_sum_le
    (fun _ _ => by positivity) hw (fun i _ => hf i)

private theorem expect_cauchy_schwarz {G : Type*} [Fintype G] [Nonempty G]
    (f g : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖𝔼 x, f x * g x‖ ^ 2 ≤ 𝔼 x, ‖g x‖ ^ 2 := by
  have h := norm_expect_mul_star_sq_le f (fun x => star (g x))
  simp only [star_star, norm_star] at h
  have h1 : (𝔼 x, ‖f x‖ ^ 2) ≤ 1 := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset G)) Finset.univ_nonempty (1 : ℝ)]
    exact Finset.expect_le_expect (fun x _ => by nlinarith [hf x, norm_nonneg (f x)])
  exact h.trans (mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ => sq_nonneg _) h1)

private def shift {V G : Type*} [AddCommGroup G] {A : V → Type*}
    (p : ∀ i, A i → G) (k : ∀ i, A i × A i) (i : V) : G :=
  p i (k i).1 - p i (k i).2

private def box {V G : Type*} [Fintype V] [DecidableEq V] [Fintype G] [AddCommGroup G]
    {A : V → Type*} [∀ i, Fintype (A i)]
    (p : ∀ i, A i → G) (f : Finset V → G → ℂ) : ℂ :=
  𝔼 k : (∀ i, A i × A i), 𝔼 x, corners f (shift p k) x

private theorem norm_expect_le_one {J : Type*} [Fintype J] (u : J → ℂ)
    (hu : ∀ j, ‖u j‖ ≤ 1) : ‖𝔼 j, u j‖ ≤ 1 := by
  have hn := RCLike.norm_expect_le (K := ℂ) (f := u) (s := Finset.univ)
  refine hn.trans ?_
  by_cases h : (Finset.univ : Finset J).Nonempty
  · exact Finset.expect_le h fun j _ => hu j
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem box_norm_le_one {V G : Type*} [Fintype V] [DecidableEq V] [Fintype G] [AddCommGroup G]
    {A : V → Type*} [∀ i, Fintype (A i)]
    (p : ∀ i, A i → G) (f : Finset V → G → ℂ) (hf : ∀ w x, ‖f w x‖ ≤ 1) :
    ‖box p f‖ ≤ 1 := by
  change ‖𝔼 k : (∀ i, A i × A i), 𝔼 x, corners f (shift p k) x‖ ≤ 1
  exact norm_expect_le_one _ fun k => norm_expect_le_one _ fun x => norm_corners_le f _ x hf

private theorem expect_prod {X Y E : Type*} [Fintype X] [Fintype Y]
    [AddCommMonoid E] [Module ℚ≥0 E] (f : X → Y → E) :
    (𝔼 p : X × Y, f p.1 p.2) = 𝔼 x, 𝔼 y, f x y := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

private def pairedDraws {V : Type*} (A : V → Type*) :
    (∀ i, A i × A i) ≃ ((∀ i, A i) × (∀ i, A i)) where
  toFun k := (fun i => (k i).1, fun i => (k i).2)
  invFun k i := (k.1 i, k.2 i)
  left_inv k := by funext i; exact Prod.eta _
  right_inv _ := rfl

private theorem box_eq_rectangle {V G : Type*} [Fintype V] [DecidableEq V]
    [Fintype G] [AddCommGroup G] {A : V → Type*} [∀ i, Fintype (A i)]
    (p : ∀ i, A i → G) (f : Finset V → G → ℂ) :
    box p f = rectangle (fun w x a => f w (x + ∑ i, p i (a i))) := by
  let D := (∀ i, A i) × (∀ i, A i)
  let e : ((∀ i, A i × A i) × G) ≃ G × D :=
    ((pairedDraws A).prodCongr (Equiv.refl G)).trans
      ((Equiv.prodComm D G).trans
        { toFun := fun (x, k) => (x - ∑ i, p i (k.2 i), k)
          invFun := fun (x, k) => (x + ∑ i, p i (k.2 i), k)
          left_inv := by intro c; simp
          right_inv := by intro c; simp })
  unfold box rectangle
  rw [← expect_prod (fun k x => corners f (shift p k) x)]
  apply Fintype.expect_equiv e
  intro c
  apply Finset.prod_congr rfl
  intro w _
  change parityConj w (f w (c.2 + ∑ i ∈ w, shift p c.1 i)) =
    parityConj w (f w ((c.2 - ∑ i, p i (c.1 i).2) +
      ∑ i, p i (select w (fun i => (c.1 i).1) (fun i => (c.1 i).2) i)))
  congr 2
  have hs (i : V) :
      p i (select w (fun i => (c.1 i).1) (fun i => (c.1 i).2) i) =
      p i (c.1 i).2 + if i ∈ w then shift p c.1 i else 0 := by
    by_cases hi : i ∈ w <;> simp [select, shift, hi]
  simp only [hs, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  abel

private theorem box_pow_le_origin {V G : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype G] [AddCommGroup G] {A : V → Type*} [∀ i, Fintype (A i)]
    (p : ∀ i, A i → G) (f : Finset V → G → ℂ) (hf : ∀ w x, ‖f w x‖ ≤ 1) :
    ‖box p f‖ ^ (2 ^ Fintype.card V : ℕ) ≤ (box p (fun _ => f ∅)).re := by
  classical
  have h := rectangle_pow_le Finset.univ (fun w x a => f w (x + ∑ i, p i (a i)))
  have he (w : Finset V) : w \ Finset.univ = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)
  simp only [Finset.card_univ, Finset.powerset_univ, he, Finset.union_empty] at h
  simp_rw [← box_eq_rectangle] at h
  refine h.trans ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : Finset V))]
  have hn := rectangle_diagonal_nonneg
    (Classical.choice (inferInstance : Nonempty V)) (fun x a => f ∅ (x + ∑ i, p i (a i)))
  rw [← box_eq_rectangle p (fun _ : Finset V => f ∅)] at hn
  rw [norm_eq_re_of_real_nonneg hn.1 hn.2]
  exact mul_le_of_le_one_right hn.2 (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun w _ => box_norm_le_one p _ (fun _ => hf w)))

private theorem corners_reindex {V W G : Type*} [Fintype V] [Fintype W] [AddCommGroup G]
    (e : V ≃ W) (f : Finset W → G → ℂ) (h : W → G) (x : G) :
    corners (fun w => f (w.map e.toEmbedding)) (fun i => h (e i)) x = corners f h x := by
  classical
  unfold corners
  apply Fintype.prod_equiv (e.finsetCongr)
  intro w
  change parityConj w (f (w.map e.toEmbedding) (x + ∑ i ∈ w, h (e i))) =
    parityConj (w.map e.toEmbedding) (f (w.map e.toEmbedding)
      (x + ∑ i ∈ w.map e.toEmbedding, h i))
  simp [parityConj]

private theorem box_change_draws {V G : Type*} [Fintype V] [DecidableEq V] [Fintype G] [AddCommGroup G]
    {A B : V → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (p : ∀ i, A i → G) (q : ∀ i, B i → G)
    (e : ∀ i, A i ≃ B i) (he : ∀ i v, p i v = q i (e i v))
    (f : Finset V → G → ℂ) :
    box p f = box q f := by
  unfold box
  apply Fintype.expect_equiv (Equiv.piCongrRight (fun i => (e i).prodCongr (e i)))
  intro k
  congr 1
  funext x
  congr 1
  funext i
  simp [shift, he]

private theorem box_eq_groupBoxMixed {n : ℕ} {G : Type*} [Fintype G] [AddCommGroup G]
    (H : Fin n → Multiset G) (f : CubeVertex n → G → ℂ) :
    box (fun i k => (H i).toList.get k) f = CubeSpec.groupBoxMixed H f := by
  classical
  unfold box CubeSpec.groupBoxMixed finiteAverage
  rw [← expect_prod (fun k x => corners f (shift (fun i l => (H i).toList.get l) k) x)]
  apply Fintype.expect_equiv
    (((pairedDraws (fun i : Fin n => Fin ((H i).toList.length))).prodCongr
      (Equiv.refl G)).trans (Equiv.prodComm _ G))
  intro c
  rfl

/- Separate the origin and the two pure faces after applying Cauchy–Schwarz. -/

private def mixedFaces {V W G : Type*} (F U V' : G → ℂ) (w : Finset (V ⊕ W)) (x : G) : ℂ := by
  classical
  exact if w.toLeft = ∅ then
    if w.toRight = ∅ then F x else star (V' x)
  else if w.toRight = ∅ then U x else 1

private theorem mixedFaces_origin {V W G : Type*} (F U V' : G → ℂ) :
    mixedFaces F U V' (∅ : Finset (V ⊕ W)) = F := by
  funext x
  have he : (∅ : Finset (V ⊕ W)) = (∅ : Finset V).disjSum (∅ : Finset W) := by simp
  rw [he]
  simp only [mixedFaces, Finset.toLeft_disjSum, Finset.toRight_disjSum]
  split <;> simp_all

private theorem mixedFaces_bound {V W G : Type*} (F U V' : G → ℂ)
    (hF : ∀ x, ‖F x‖ ≤ 1) (hU : ∀ x, ‖U x‖ ≤ 1) (hV : ∀ x, ‖V' x‖ ≤ 1) :
    ∀ w : Finset (V ⊕ W), ∀ x, ‖mixedFaces F U V' w x‖ ≤ 1 := by
  intro w x
  unfold mixedFaces
  split <;> split <;> simp [hF, hU, hV]

private theorem corners_mixedFaces {V W G : Type*} [Fintype V] [Fintype W] [AddCommGroup G]
    (h : V → G) (k : W → G) (F U V' : G → ℂ) (x : G) :
    corners (mixedFaces F U V') (Sum.elim h k) x =
      F x * omitted h U x * star (omitted k V' x) := by
  classical
  let g (s : Finset V) (t : Finset W) :=
    parityConj s (parityConj t (mixedFaces F U V' (s.disjSum t)
      (x + ∑ i ∈ s, h i + ∑ i ∈ t, k i)))
  have hg : corners (mixedFaces F U V') (Sum.elim h k) x = ∏ s, ∏ t, g s t := by
    unfold corners
    rw [← Fintype.prod_prod_type (f := fun p : Finset V × Finset W => g p.1 p.2)]
    apply Fintype.prod_equiv Finset.sumEquiv.toEquiv
    intro w
    obtain ⟨⟨s,t⟩, rfl⟩ := Finset.sumEquiv.symm.surjective w
    simp [g, parityConj_sum, Finset.sum_disjSum, add_assoc]
  rw [hg, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : Finset V))]
  have hzero : (∏ t, g ∅ t) = F x * star (omitted k V' x) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : Finset W))]
    congr 1
    · simp [g, mixedFaces, parityConj]
    · unfold omitted
      rw [star_prod]
      apply Finset.prod_congr rfl
      intro t ht
      have ht' := (Finset.mem_erase.mp ht).1
      by_cases htEven : Even t.card <;> simp [g, mixedFaces, ht', parityConj, htEven]
  have hrest : (∏ s ∈ (Finset.univ : Finset (Finset V)).erase ∅, ∏ t, g s t) =
      omitted h U x := by
    unfold omitted
    apply Finset.prod_congr rfl
    intro s hs
    have hs' := (Finset.mem_erase.mp hs).1
    rw [Finset.prod_eq_single (∅ : Finset W)]
    · simp [g, mixedFaces, hs', parityConj]
    · intro t _ ht
      simp [g, mixedFaces, hs', ht, parityConj]
    · simp
  rw [hzero, hrest]
  ring

private theorem derivative_pair_translate {V G : Type*} [Fintype V] [Fintype G]
    [AddCommGroup G] (k : V → G) (f : G → ℂ) (h₀ h₁ : G) :
    (𝔼 x, derivative k (fun y => star (f (y + h₀)) * f (y + h₁)) x) =
      𝔼 x, derivative k (delta (h₀ - h₁) f) x := by
  unfold delta
  simp only [derivative_mul, derivative_star, derivative_translate]
  let D := derivative k f
  change (𝔼 x, star (D (x + h₀)) * D (x + h₁)) =
    𝔼 x, D x * star (D (x + (h₀ - h₁)))
  apply Fintype.expect_equiv (Equiv.addRight h₁)
  intro x
  change star (D (x + h₀)) * D (x + h₁) =
    D (x + h₁) * star (D (x + h₁ + (h₀ - h₁)))
  rw [show x + h₁ + (h₀ - h₁) = x + h₀ by abel, mul_comm]

universe u uIndex

private def SumFamily {V W : Type*} (A : V → Type u) (B : W → Type u) : V ⊕ W → Type u :=
  Sum.elim A B

private instance {V W : Type*} (A : V → Type u) (B : W → Type u)
    [fa : ∀ i, Fintype (A i)] [fb : ∀ j, Fintype (B j)] (v : V ⊕ W) :
    Fintype (SumFamily A B v) := by
  cases v with
  | inl i => exact fa i
  | inr j => exact fb j

private def sumSamples {V W G : Type*} {A : V → Type u} {B : W → Type u}
    (p : ∀ i, A i → G) (q : ∀ j, B j → G) (v : V ⊕ W) : SumFamily A B v → G :=
  match v with
  | .inl i => p i
  | .inr j => q j

private theorem box_sum {V W G : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Fintype G] [AddCommGroup G] {A : V → Type u} {B : W → Type u}
    [∀ i, Fintype (A i)] [∀ j, Fintype (B j)]
    (p : ∀ i, A i → G) (q : ∀ j, B j → G) (f : Finset (V ⊕ W) → G → ℂ) :
    box (sumSamples p q) f =
      𝔼 k : (∀ i, A i × A i), 𝔼 l : (∀ j, B j × B j),
        𝔼 x, corners f (Sum.elim (shift p k) (shift q l)) x := by
  rw [← expect_prod (fun k l => 𝔼 x, corners f (Sum.elim (shift p k) (shift q l)) x)]
  unfold box
  apply Fintype.expect_equiv
    (Equiv.sumPiEquivProdPi (fun v => SumFamily A B v × SumFamily A B v))
  intro k
  congr 1
  funext x
  congr 1
  funext v
  cases v <;> rfl

private theorem delta_bound {G : Type*} [AddCommGroup G] (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (h x : G) : ‖delta h f x‖ ≤ 1 := by
  rw [delta, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf x)).trans (hf _)

/-- The power inequality for a pair of pure faces, before averaging their last shifts. -/
private theorem paired_faces_bound {V G : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype G] [AddCommGroup G] {A B : V → Type u}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (p : ∀ i, A i → G) (q : ∀ i, B i → G) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (h₀ h₁ : G) :
    ‖𝔼 k : (∀ i, A i × A i), 𝔼 l : (∀ i, B i × B i), 𝔼 x,
      (star (f (x + h₀)) * omitted (shift p k) (delta h₀ f) x) *
        star (star (f (x + h₁)) * omitted (shift q l) (delta h₁ f) x)‖ ^
      (2 ^ (2 * Fintype.card V) : ℕ) ≤
        (𝔼 k : (∀ i, A i × A i), 𝔼 l : (∀ i, B i × B i), 𝔼 x,
          derivative (Sum.elim (shift p k) (shift q l)) (delta (h₀ - h₁) f) x).re := by
  let F (x : G) : ℂ := star (f (x + h₀)) * f (x + h₁)
  let U := delta h₀ f
  let W := delta h₁ f
  have hm : (𝔼 k : (∀ i, A i × A i), 𝔼 l : (∀ i, B i × B i), 𝔼 x,
      (star (f (x + h₀)) * omitted (shift p k) U x) *
        star (star (f (x + h₁)) * omitted (shift q l) W x)) =
      box (sumSamples p q) (mixedFaces F U W) := by
    rw [box_sum]
    apply Finset.expect_congr rfl
    intro k _
    apply Finset.expect_congr rfl
    intro l _
    apply Finset.expect_congr rfl
    intro x _
    rw [corners_mixedFaces]
    simp only [F, star_mul, star_star]
    ring
  have hd : (𝔼 k : (∀ i, A i × A i), 𝔼 l : (∀ i, B i × B i), 𝔼 x,
        derivative (Sum.elim (shift p k) (shift q l)) (delta (h₀ - h₁) f) x) =
      box (sumSamples p q) (fun _ => F) := by
    rw [box_sum]
    apply Finset.expect_congr rfl
    intro k _
    apply Finset.expect_congr rfl
    intro l _
    exact (derivative_pair_translate _ f h₀ h₁).symm
  rw [hm, hd]
  have : Nonempty (V ⊕ V) := ⟨Sum.inl (Classical.choice inferInstance)⟩
  have hbF (x : G) : ‖F x‖ ≤ 1 := by
    simp only [F, norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)
  have hb := box_pow_le_origin (sumSamples p q) (mixedFaces F U W)
    (mixedFaces_bound F U W hbF (delta_bound f hf h₀) (delta_bound f hf h₁))
  rwa [Fintype.card_sum, ← two_mul, mixedFaces_origin] at hb

private theorem expect_fubini {I X E : Type*} [Fintype I] [Fintype X]
    [AddCommMonoid E] [Module ℚ≥0 E]
    {A : I → Type*} [∀ i, Fintype (A i)] (f : ∀ i, A i → X → E) :
    (𝔼 x, 𝔼 i, 𝔼 a, f i a x) = 𝔼 i, 𝔼 a, 𝔼 x, f i a x := by
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro i _
  exact Finset.expect_comm _ _ _

private theorem expect_correlation {I : Type*} [Fintype I]
    {A : I → Type*} [∀ i, Fintype (A i)] (g : ∀ i, A i → ℂ) :
    (𝔼 i, 𝔼 a, g i a) * star (𝔼 i, 𝔼 a, g i a) =
      𝔼 i, 𝔼 j, 𝔼 a, 𝔼 b, g i a * star (g j b) := by
  change (𝔼 i, 𝔼 a, g i a) * (starRingEnd ℂ) (𝔼 i, 𝔼 a, g i a) = _
  simp_rw [map_expect (starRingEnd ℂ)]
  rw [Fintype.expect_mul_expect]
  apply Finset.expect_congr rfl
  intro i _
  apply Finset.expect_congr rfl
  intro j _
  exact Fintype.expect_mul_expect _ _

private theorem expect_re {I : Type*} [Fintype I] (g : I → ℂ) :
    (𝔼 i, g i).re = 𝔼 i, (g i).re := by
  exact map_expect (Complex.reLm.restrictScalars ℚ≥0) _ _

private theorem correlation_cauchy_schwarz {I G : Type*}
    [Fintype I] [Fintype G] [AddCommGroup G]
    {A : I → Type*} [∀ i, Fintype (A i)] (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (g : ∀ i, A i → G → ℂ) (η : ℝ) (hη : 0 ≤ η)
    (hm : η ≤ (𝔼 x, f x * (𝔼 i, 𝔼 a, g i a x)).re) :
    η ^ 2 ≤ (𝔼 i, 𝔼 j, 𝔼 a, 𝔼 b, 𝔼 x, g i a x * star (g j b x)).re := by
  have hc := expect_cauchy_schwarz f (fun x => 𝔼 i, 𝔼 a, g i a x) hf
  refine ((pow_le_pow_left₀ hη (hm.trans (Complex.re_le_norm _)) 2).trans hc).trans_eq ?_
  have hfubini :
      (𝔼 x, 𝔼 i, 𝔼 j, 𝔼 a, 𝔼 b, g i a x * star (g j b x)) =
        𝔼 i, 𝔼 j, 𝔼 a, 𝔼 b, 𝔼 x, g i a x * star (g j b x) := by
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro i _
    conv_lhs => rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro j _
    exact expect_fubini (fun a b x => g i a x * star (g j b x))
  rw [← hfubini]
  simp_rw [← expect_correlation]
  rw [expect_sq_norm_cast, Complex.ofReal_re]

private theorem expect_re_pow_le {I : Type*} [Fintype I] [Nonempty I]
    (g : I → ℂ) (n : ℕ) (η : ℝ) (hη : 0 ≤ η) (hh : η ≤ (𝔼 i, g i).re) :
    η ^ n ≤ 𝔼 i, ‖g i‖ ^ n := by
  refine (pow_le_pow_left₀ hη (hh.trans ?_) n).trans
    (expect_pow_le _ (fun i => norm_nonneg (g i)) n)
  rw [expect_re]
  exact Finset.expect_le_expect fun i _ => Complex.re_le_norm _

private theorem paired_faces_average {I V G : Type*} [Fintype I] [Nonempty I]
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype G] [AddCommGroup G]
    {A : I → V → Type u} {T : I → Type*} [∀ i, ∀ v, Fintype (A i v)]
    [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
    (p : ∀ i v, A i v → G) (h : ∀ i, T i → G)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (η : ℝ) (hη : 0 ≤ η)
    (hm : η ≤ (𝔼 i, 𝔼 t, 𝔼 k : (∀ v, A i v × A i v), 𝔼 x,
      derivative (shift (p i) k) (delta (h i t) f) x).re) :
    η ^ (2 ^ (2 * Fintype.card V + 1) : ℕ) ≤
      𝔼 i, 𝔼 j, 𝔼 a : T i, 𝔼 b : T j,
        (𝔼 k : (∀ v, A i v × A i v), 𝔼 l : (∀ v, A j v × A j v), 𝔼 x,
          derivative (Sum.elim (shift (p i) k) (shift (p j) l))
            (delta (h i a - h j b) f) x).re := by
  let g (i : I) (a : T i × (∀ v, A i v × A i v)) (x : G) :=
    star (f (x + h i a.1)) * omitted (shift (p i) a.2) (delta (h i a.1) f) x
  have hreorder :
      (𝔼 i, 𝔼 t, 𝔼 k : (∀ v, A i v × A i v), 𝔼 x,
        derivative (shift (p i) k) (delta (h i t) f) x) =
      𝔼 x, f x * (𝔼 i, 𝔼 a, g i a x) := by
    conv_rhs => simp only [Finset.mul_expect]
    rw [expect_fubini]
    apply Finset.expect_congr rfl
    intro i _
    rw [expect_prod (fun t k => 𝔼 x, f x * g i (t,k) x)]
    apply Finset.expect_congr rfl
    intro t _
    apply Finset.expect_congr rfl
    intro k _
    apply Finset.expect_congr rfl
    intro x _
    rw [derivative_origin]
    simp only [delta, g, mul_assoc]
  rw [hreorder] at hm
  have hc := correlation_cauchy_schwarz f hf g η hη hm
  let R (i j : I) (a : T i) (b : T j) :=
    𝔼 k : (∀ v, A i v × A i v), 𝔼 l : (∀ v, A j v × A j v), 𝔼 x,
      g i (a, k) x * star (g j (b, l) x)
  have horder :
      (𝔼 i, 𝔼 j, 𝔼 a, 𝔼 b, 𝔼 x, g i a x * star (g j b x)) =
      𝔼 i, 𝔼 j, 𝔼 a : T i, 𝔼 b : T j, R i j a b := by
    apply Finset.expect_congr rfl
    intro i _
    apply Finset.expect_congr rfl
    intro j _
    rw [expect_prod (fun a k => 𝔼 b, 𝔼 x, g i (a,k) x * star (g j b x))]
    apply Finset.expect_congr rfl
    intro a _
    conv_lhs =>
      enter [2, k]
      rw [expect_prod (fun b l => 𝔼 x, g i (a,k) x * star (g j (b,l) x))]
    exact Finset.expect_comm _ _ _
  rw [horder] at hc
  let n := 2 ^ (2 * Fintype.card V)
  have hj : (η ^ 2) ^ n ≤ 𝔼 i, 𝔼 j, 𝔼 a : T i, 𝔼 b : T j, ‖R i j a b‖ ^ n := by
    apply (expect_re_pow_le _ n _ (sq_nonneg η) hc).trans
    apply Finset.expect_le_expect
    intro i _
    refine (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) _).trans ?_
    refine (expect_pow_le _ (fun _ => norm_nonneg _) _).trans ?_
    apply Finset.expect_le_expect
    intro j _
    refine (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) _).trans ?_
    refine (expect_pow_le _ (fun _ => norm_nonneg _) _).trans ?_
    apply Finset.expect_le_expect
    intro a _
    refine (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) _).trans ?_
    exact expect_pow_le _ (fun _ => norm_nonneg _) _
  rw [← pow_mul, show 2 * n = 2 ^ (2 * Fintype.card V + 1) by simp [n, pow_succ']] at hj
  refine hj.trans ?_
  apply Finset.expect_le_expect
  intro i _
  apply Finset.expect_le_expect
  intro j _
  apply Finset.expect_le_expect
  intro a _
  apply Finset.expect_le_expect
  intro b _
  exact paired_faces_bound (p i) (p j) f hf (h i a) (h j b)

private theorem box_reindex {V W G : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Fintype G] [AddCommGroup G]
    {A : W → Type*} [∀ i, Fintype (A i)] (e : V ≃ W)
    (p : ∀ i, A i → G) (f : Finset W → G → ℂ) :
    box (fun i => p (e i)) (fun w => f (w.map e.toEmbedding)) = box p f := by
  unfold box
  apply Fintype.expect_equiv (Equiv.piCongrLeft (fun i => A i × A i) e)
  intro k
  apply Finset.expect_congr rfl
  intro x _
  rw [← corners_reindex e]
  congr 1
  funext i
  simp [shift]

/- Occurrence-indexed draws and their product law. -/

private abbrev Draw {G : Type*} (H : Multiset G) := Fin H.toList.length

private def drawValue {G : Type*} (H : Multiset G) (i : Draw H) : G := H.toList.get i

private def drawDifference {G : Type*} [Sub G] (H : Multiset G) (a : Draw H × Draw H) : G :=
  drawValue H a.1 - drawValue H a.2

private theorem groupBox_reindex {V G : Type*} [Fintype V] [DecidableEq V]
    [Fintype G] [AddCommGroup G] {n : ℕ} (e : V ≃ Fin n)
    (H : Fin n → Multiset G) (f : G → ℂ) :
    box (fun i => drawValue (H (e i))) (fun _ => f) = CubeSpec.groupBox H f := by
  calc
    _ = box (fun i => drawValue (H i)) (fun _ => f) :=
      box_reindex e (fun i => drawValue (H i)) (fun _ => f)
    _ = _ := box_eq_groupBoxMixed H (fun _ => f)

private def finSumUnitEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) :=
  ((Equiv.refl (Fin n)).sumCongr (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv

private theorem finSumUnit_left {n : ℕ} (i : Fin n) :
    finSumUnitEquiv n (.inl i) = i.castSucc := by
  simp [finSumUnitEquiv, finSumFinEquiv_apply_left]
  rfl

private theorem finSumUnit_right {n : ℕ} (i : Unit) :
    finSumUnitEquiv n (.inr i) = Fin.last n := by
  simp [finSumUnitEquiv, finSumFinEquiv_apply_right]
  rfl

private theorem box_sample_congr {V G : Type*} [Fintype V] [DecidableEq V] [Fintype G]
    [AddCommGroup G] (H : V → Multiset G) {A : V → Type*} [∀ i, Fintype (A i)]
    (p : ∀ i, A i → G) (he : ∀ i, ∃ e : A i ≃ Draw (H i), ∀ a, p i a = drawValue (H i) (e a))
    (f : Finset V → G → ℂ) :
    box p f = box (fun i => drawValue (H i)) f := by
  choose e he using he
  exact box_change_draws p _ e he f

private theorem draw_congr_of_eq {G : Type*} {S T : Multiset G} (h : S = T) :
    ∃ e : Draw S ≃ Draw T, ∀ a, drawValue S a = drawValue T (e a) := by
  subst T
  exact ⟨Equiv.refl _, fun _ => rfl⟩

private theorem box_snoc {n : ℕ} {G : Type*} [Fintype G] [AddCommGroup G]
    (K : Fin n → Multiset G) (H : Multiset G) (f : G → ℂ) :
    CubeSpec.groupBox (Fin.snoc K H) f =
      𝔼 a : Draw H × Draw H, 𝔼 k : (∀ i, Draw (K i) × Draw (K i)), 𝔼 x,
        derivative (shift (fun i => drawValue (K i)) k) (delta (drawDifference H a) f) x := by
  rw [← groupBox_reindex (finSumUnitEquiv n)]
  let q := @sumSamples (Fin n) Unit G (fun i => Draw (K i)) (fun _ => Draw H)
    (fun i => drawValue (K i)) (fun _ => drawValue H)
  have hq : box q (fun _ => f) =
      box (fun i => drawValue ((Fin.snoc K H : Fin (n + 1) → Multiset G) (finSumUnitEquiv n i))) (fun _ => f) := by
    apply box_sample_congr
    rintro (i | u)
    · exact draw_congr_of_eq (by simp only [finSumUnit_left, Fin.snoc_castSucc])
    · exact draw_congr_of_eq (by simp only [finSumUnit_right, Fin.snoc_last])
  rw [← hq, box_sum, Finset.expect_comm]
  apply Fintype.expect_equiv
    ({ toFun := fun a => a ()
       invFun := fun a _ => a
       left_inv := by intro a; funext v; cases v; rfl
       right_inv := fun _ => rfl } : (Unit → Draw H × Draw H) ≃ (Draw H × Draw H))
  intro a
  apply Finset.expect_congr rfl
  intro k _
  apply Finset.expect_congr rfl
  intro x _
  let v := drawDifference H (a ())
  have hh : shift (fun _ : Unit => drawValue H) a = (fun _ => v) := by
    funext w
    cases w
    rfl
  change derivative (Sum.elim _ (shift (fun _ : Unit => drawValue H) a)) f x = _
  rw [hh, derivative_sum_unit]
  rfl

private theorem box_append {n m : ℕ} {G : Type*} [Fintype G] [AddCommGroup G]
    (K : Fin n → Multiset G) (L : Fin m → Multiset G) (f : G → ℂ) :
    (𝔼 k : (∀ i, Draw (Fin.append K L i) × Draw (Fin.append K L i)), 𝔼 x,
      derivative (shift (fun i => drawValue (Fin.append K L i)) k) f x) =
      𝔼 k : (∀ i, Draw (K i) × Draw (K i)), 𝔼 l : (∀ i, Draw (L i) × Draw (L i)), 𝔼 x,
        derivative (Sum.elim (shift (fun i => drawValue (K i)) k)
          (shift (fun i => drawValue (L i)) l)) f x := by
  change box (fun i => drawValue (Fin.append K L i)) (fun _ => f) = _
  refine (box_eq_groupBoxMixed (Fin.append K L) (fun _ => f)).trans ?_
  change CubeSpec.groupBox (Fin.append K L) f = _
  rw [← groupBox_reindex finSumFinEquiv]
  let q := @sumSamples (Fin n) (Fin m) G (fun i => Draw (K i)) (fun i => Draw (L i))
    (fun i => drawValue (K i)) (fun i => drawValue (L i))
  have hq : box q (fun _ => f) =
      box (fun i => drawValue (Fin.append K L (finSumFinEquiv i))) (fun _ => f) := by
    apply box_sample_congr
    rintro (i | j)
    · exact draw_congr_of_eq (by rw [finSumFinEquiv_apply_left]; exact (Fin.append_left _ _ _).symm)
    · exact draw_congr_of_eq (by simp only [finSumFinEquiv_apply_right, Fin.append_right])
  rw [← hq, box_sum]
  rfl

open private list_perm_draws from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

private theorem ofFn_product {α β : Type*} (s : List α) (t : List β) :
    List.ofFn (fun i : Fin (s.length * t.length) =>
      (s.get (finProdFinEquiv.symm i).1, t.get (finProdFinEquiv.symm i).2)) =
      s ×ˢ t := by
  rw [List.ofFn_mul]
  change _ = s.flatMap (fun a => t.map (Prod.mk a))
  rw [List.flatMap_def]
  congr 1
  rw [← List.ofFn_getElem_eq_map]
  congr 1
  funext i
  rw [← List.ofFn_getElem_eq_map]
  congr 1
  funext j
  have he : (⟨(i : ℕ) * t.length + j, by
      calc
        (i : ℕ) * t.length + j < ((i : ℕ) + 1) * t.length := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_lt_add_left j.isLt _
        _ ≤ s.length * t.length := Nat.mul_le_mul_right _ i.isLt⟩ :
      Fin (s.length * t.length)) = finProdFinEquiv (i, j) := by
    apply Fin.ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  simp [he, List.get_eq_getElem]

private theorem difference_draws {G : Type*} [Sub G] (S T : Multiset G) :
    ∃ e : Draw S × Draw T ≃ Draw (ConcatenationSpec.multisetDifference S T),
      ∀ a, drawValue (ConcatenationSpec.multisetDifference S T) (e a) =
        drawValue S a.1 - drawValue T a.2 := by
  let z : Fin (S.toList.length * T.toList.length) → G := fun i =>
    drawValue S (finProdFinEquiv.symm i).1 - drawValue T (finProdFinEquiv.symm i).2
  have hlist : List.ofFn z = (S.toList ×ˢ T.toList).map (fun a => a.1 - a.2) := by
    rw [← ofFn_product, List.map_ofFn]
    rfl
  have hperm : (List.ofFn z).Perm (ConcatenationSpec.multisetDifference S T).toList := by
    apply Multiset.coe_eq_coe.mp
    rw [hlist, ← Multiset.map_coe, ← Multiset.coe_product, Multiset.coe_toList,
      Multiset.coe_toList, Multiset.coe_toList]
    rfl
  obtain ⟨e, he⟩ := list_perm_draws hperm
  refine ⟨finProdFinEquiv.trans ((finCongr (List.length_ofFn (f := z)).symm).trans e), fun a => ?_⟩
  change (ConcatenationSpec.multisetDifference S T).toList.get
    (e ((finCongr (List.length_ofFn (f := z)).symm) (finProdFinEquiv a))) = _
  rw [← he, List.get_ofFn]
  change z (finProdFinEquiv a) = _
  change drawValue S (finProdFinEquiv.symm (finProdFinEquiv a)).1 -
    drawValue T (finProdFinEquiv.symm (finProdFinEquiv a)).2 = _
  rw [Equiv.symm_apply_apply]

private theorem expect_difference_draws {G E : Type*} [AddCommGroup G]
    [AddCommMonoid E] [Module ℚ≥0 E] (S T : Multiset G) (g : G → E) :
    (𝔼 a : Draw T × Draw T, 𝔼 b : Draw S × Draw S,
      g (drawDifference T a - drawDifference S b)) =
      𝔼 c : Draw (ConcatenationSpec.multisetDifference S T) ×
        Draw (ConcatenationSpec.multisetDifference S T),
          g (drawDifference (ConcatenationSpec.multisetDifference S T) c) := by
  obtain ⟨e, he⟩ := difference_draws S T
  rw [← expect_prod (fun a b => g (drawDifference T a - drawDifference S b))]
  let q : (Draw T × Draw T) × (Draw S × Draw S) ≃ (Draw S × Draw T) × (Draw S × Draw T) :=
    { toFun := fun c => ((c.2.2, c.1.2), (c.2.1, c.1.1))
      invFun := fun c => ((c.2.2, c.1.2), (c.2.1, c.1.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Fintype.expect_equiv (q.trans (e.prodCongr e))
  intro c
  congr 1
  change drawDifference T c.1 - drawDifference S c.2 =
    drawValue _ (e (c.2.2, c.1.2)) - drawValue _ (e (c.2.1, c.1.1))
  rw [he, he]
  unfold drawDifference
  abel

private theorem box_duplicated {n : ℕ} {G : Type*} [Fintype G] [AddCommGroup G]
    (K L : Fin n → Multiset G) (S T : Multiset G) (f : G → ℂ) :
    CubeSpec.groupBox (Fin.snoc (Fin.append K L) (ConcatenationSpec.multisetDifference S T)) f =
      𝔼 a : Draw T × Draw T, 𝔼 b : Draw S × Draw S,
        𝔼 k : (∀ i, Draw (K i) × Draw (K i)), 𝔼 l : (∀ i, Draw (L i) × Draw (L i)), 𝔼 x,
          derivative (Sum.elim (shift (fun i => drawValue (K i)) k)
            (shift (fun i => drawValue (L i)) l))
              (delta (drawDifference T a - drawDifference S b) f) x := by
  rw [box_snoc]
  simp_rw [box_append]
  exact (expect_difference_draws S T (fun v =>
    𝔼 k : (∀ i, Draw (K i) × Draw (K i)), 𝔼 l : (∀ i, Draw (L i) × Draw (L i)), 𝔼 x,
      derivative (Sum.elim (shift (fun i => drawValue (K i)) k)
        (shift (fun i => drawValue (L i)) l)) (delta v f) x)).symm

private theorem derivative_empty {V G : Type*} [Fintype V] [IsEmpty V] [AddCommGroup G]
    (h : V → G) (f : G → ℂ) (x : G) : derivative h f x = f x := by
  classical
  have hU : (Finset.univ : Finset (Finset V)) = {∅} := by
    ext s
    simpa only [Finset.mem_univ, Finset.mem_singleton, true_iff] using Finset.eq_empty_of_isEmpty s
  simp only [derivative, corners, hU, Finset.prod_singleton, Finset.sum_empty, add_zero, parityConj,
    Finset.card_empty]
  exact ite_eq_left (by decide : Even (0 : ℕ))

private theorem duplication_zero {G I : Type*} [Fintype G] [AddCommGroup G]
    [Fintype I] [Nonempty I] (H : I → Multiset G) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (η : ℝ) (hη : 0 ≤ η)
    (hm : η ≤ (𝔼 i, 𝔼 a : Draw (H i) × Draw (H i), 𝔼 x,
      delta (drawDifference (H i) a) f x).re) :
    η ^ 2 ≤ 𝔼 i, 𝔼 j, 𝔼 a : Draw (H i) × Draw (H i), 𝔼 b : Draw (H j) × Draw (H j),
      (𝔼 x, delta (drawDifference (H i) a - drawDifference (H j) b) f x).re := by
  let g (i : I) (a : Draw (H i) × Draw (H i)) (x : G) :=
    star (f (x + drawDifference (H i) a))
  have hreorder : (𝔼 x, f x * (𝔼 i, 𝔼 a, g i a x)) =
      𝔼 i, 𝔼 a : Draw (H i) × Draw (H i), 𝔼 x, delta (drawDifference (H i) a) f x := by
    simp only [Finset.mul_expect]
    exact expect_fubini _
  have h := correlation_cauchy_schwarz f hf g η hη (by rwa [hreorder])
  refine h.trans_eq ?_
  simp only [expect_re]
  apply Finset.expect_congr rfl
  intro i _
  apply Finset.expect_congr rfl
  intro j _
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro b _
  let h₀ := drawDifference (H i) a
  let h₁ := drawDifference (H j) b
  have e : (𝔼 x, g i a x * star (g j b x)) = (𝔼 x, delta (h₀ - h₁) f x) := by
    apply Fintype.expect_equiv (Equiv.addRight h₁)
    intro x
    change star (f (x + h₀)) * star (star (f (x + h₁))) =
      f (x + h₁) * star (f (x + h₁ + (h₀ - h₁)))
    rw [star_star, show x + h₁ + (h₀ - h₁) = x + h₀ by abel, mul_comm]
  simpa only [expect_re] using congrArg Complex.re e

theorem duplication : ConcatenationSpec.duplicationStatement := by
  classical
  intro G I _ _ _ _ n K H f hf _ hH η hη hm
  have (i : I) : Nonempty (Draw (H i)) := by
    apply Fin.pos_iff_nonempty.mp
    exact Nat.pos_of_ne_zero (fun h => hH i (Multiset.card_eq_zero.mp (by simpa using h)))
  simp_rw [box_snoc] at hm
  rw [← expect_re] at hm
  simp_rw [box_duplicated]
  rw [expect_prod (fun i j => (𝔼 a : Draw (H i) × Draw (H i),
    𝔼 b : Draw (H j) × Draw (H j), 𝔼 k : (∀ v, Draw (K i v) × Draw (K i v)),
    𝔼 l : (∀ v, Draw (K j v) × Draw (K j v)), 𝔼 x,
      derivative (Sum.elim (shift (fun v => drawValue (K i v)) k)
        (shift (fun v => drawValue (K j v)) l))
        (delta (drawDifference (H i) a - drawDifference (H j) b) f) x).re)]
  by_cases hn : n = 0
  · subst n
    simp only [derivative_empty, Finset.univ_unique, Finset.expect_singleton,
      Nat.mul_zero, Nat.zero_add, pow_one] at hm ⊢
    simpa only [expect_re] using duplication_zero H f hf η hη hm
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    have h := paired_faces_average (fun i v => drawValue (K i v))
      (fun i => drawDifference (H i)) f hf η hη hm
    rw [Fintype.card_fin] at h
    simp only [expect_re] at h ⊢
    exact h

private theorem difference_nonempty {G : Type*} [Sub G] {S T : Multiset G}
    (hS : S ≠ 0) (hT : T ≠ 0) : ConcatenationSpec.multisetDifference S T ≠ 0 := by
  apply Multiset.card_pos.mp
  simp only [ConcatenationSpec.multisetDifference, Multiset.card_map]
  change 0 < (S ×ˢ T).card
  rw [Multiset.card_product]
  exact Nat.mul_pos (Multiset.card_pos.mpr hS) (Multiset.card_pos.mpr hT)

private theorem map_difference {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    (q : G →+ G') (S T : Multiset G) :
    (ConcatenationSpec.multisetDifference S T).map q =
      ConcatenationSpec.multisetDifference (S.map q) (T.map q) := by
  simp only [ConcatenationSpec.multisetDifference, Multiset.product,
    Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, map_sub]

private def finiteConcatenation (d bound power : ℕ) : Prop :=
  ∀ {G : Type} {I : Type uIndex} [Fintype G] [AddCommGroup G] [Fintype I] [Nonempty I]
    (H : Fin d → I → Multiset G) (f : G → ℂ), (∀ x, ‖f x‖ ≤ 1) → (∀ j i, H j i ≠ 0) →
    ∀ η : ℝ, 0 ≤ η →
    η ≤ 𝔼 i, (CubeSpec.groupBox (fun j => H j i) f).re →
    ∃ (k m : ℕ) (_ : 0 < k) (_ : k ≤ bound) (_ : m ≤ bound)
      (j : Fin k → Fin d) (α β : Fin k → Fin m),
      (∀ t, α t ≠ β t) ∧
      η ^ power ≤ 𝔼 i : Fin m → I, (CubeSpec.groupBox
        (fun t => ConcatenationSpec.multisetDifference (H (j t) (i (α t))) (H (j t) (i (β t))))
          f).re

open private eq_of_cast_eq cyclicExtend_apply cyclicExtend_eq_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

private theorem norm_cyclicExtend_le {m B : ℕ} {f : ℤ →₀ ℂ}
    (hB : ∀ n ∈ f.support, |n| ≤ (B : ℤ))
    (hm : 2 * B < m) (hf : OneBoundedOnIntegers f) :
    ∀ y, ‖BoxSpec.cyclicExtend m f.support f y‖ ≤ 1 := by
  intro y
  change ‖Box.cyclicExtend m f.support f y‖ ≤ 1
  by_cases hy : ∃ n ∈ f.support, (n : ZMod m) = y
  · obtain ⟨n, hn, rfl⟩ := hy
    rw [cyclicExtend_apply (f := ⇑f) (m := m) ?_ hn]
    · exact hf n
    · intro a ha b hb hab
      apply eq_of_cast_eq hab
      have hab' := (abs_sub b a).trans (add_le_add (hB b hb) (hB a ha))
      omega
  · rw [cyclicExtend_eq_zero (m := m) (S := f.support) f hy]
    simp

private theorem integerBox_re_transfer {n m B : ℕ} [NeZero m]
    (H : Fin n → Multiset ℤ) (f : ℤ →₀ ℂ)
    (hf : ∀ x ∈ f.support, |x| ≤ (B : ℤ)) (hH : ∀ j x, x ∈ H j → |x| ≤ (B : ℤ))
    (hm : (2 * n + 2) * B < m) :
    (CubeSpec.groupBox (fun j => (H j).map (Int.castAddHom (ZMod m)))
      (BoxSpec.cyclicExtend m f.support f)).re = (m : ℝ)⁻¹ * (CubeSpec.integerBox H f).re := by
  change (CubeSpec.groupBoxMixed (fun i => (H i).map (fun x : ℤ => (x : ZMod m)))
    (fun _ => BoxSpec.cyclicExtend m f.support f)).re = _
  rw [Box.integerBox_transfer H (fun _ => f) B (fun _ => hf) hH hm]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rfl

private theorem difference_bound {S T : Multiset ℤ} {D : ℝ}
    (hS : ∀ n ∈ S, (|n| : ℝ) ≤ D) (hT : ∀ n ∈ T, (|n| : ℝ) ≤ D)
    {x : ℤ} (hx : x ∈ ConcatenationSpec.multisetDifference S T) : (|x| : ℝ) ≤ 2 * D := by
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := Multiset.mem_map.mp hx
  have hmem : a ∈ S ∧ b ∈ T := Multiset.mem_product.mp hab
  push_cast
  exact (abs_sub (a : ℝ) (b : ℝ)).trans (by linarith [hS a hmem.1, hT b hmem.2])

/- Transfer from a cyclic group with modulus proportional to the interval length. -/

private theorem finite_to_integer
    (hfinite : ∀ d : ℕ, 0 < d → ∃ bound power : ℕ, 2 ≤ bound ∧ 0 < power ∧
      finiteConcatenation.{uIndex} d bound power) : ConcatenationSpec.concatenationStatement.{uIndex} := by
  classical
  intro d hd
  obtain ⟨bound, power, hb, hp, hfinite⟩ := hfinite d hd
  refine ⟨bound, power, hp, ?_⟩
  intro C hC
  let b := ⌈2 * C⌉₊ + 1
  let M := (2 * (max d bound) + 2) * b + 1
  have hb₀ : 0 < b := by dsimp [b]; omega
  have hM : 0 < M := by dsimp [M]; omega
  have hbC : 2 * C ≤ (b : ℝ) := (Nat.le_ceil _).trans (by dsimp [b]; push_cast; linarith)
  have hcM : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨(M : ℝ) / (M : ℝ) ^ power, by positivity, ?_⟩
  intro I _ _ N H f hf hsupport hH hbound δ hδ hη
  by_cases hN : N = 0
  · subst N
    let j : Fin 1 → Fin d := fun _ => ⟨0, hd⟩
    let α : Fin 1 → Fin 2 := fun _ => 1
    let β : Fin 1 → Fin 2 := fun _ => 0
    refine ⟨1, 2, by decide, by omega, hb, j, α, β, fun _ => by decide, ?_⟩
    simp only [Nat.cast_zero, mul_zero]
    exact Finset.expect_nonneg fun i _ =>
      (Box.integerBox_nonneg _ f Nat.one_pos fun t => difference_nonempty (hH _ _) (hH _ _)).2
  · let m := M * N
    let B := b * N
    have hm : 0 < m := Nat.mul_pos hM (Nat.pos_of_ne_zero hN)
    let : NeZero m := ⟨hm.ne'⟩
    have hroom (n : ℕ) (hn : n ≤ max d bound) : (2 * n + 2) * B < m := by
      change (2 * n + 2) * (b * N) < M * N
      rw [← mul_assoc]
      apply Nat.mul_lt_mul_of_pos_right _ (Nat.pos_of_ne_zero hN)
      apply lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega : 2 * n + 2 ≤ 2 * max d bound + 2))
      dsimp [M]
      omega
    have hroom₀ : 2 * B < m := by simpa using hroom 0 (Nat.zero_le _)
    have hfB (x : ℤ) (hx : x ∈ f.support) : |x| ≤ (B : ℤ) := by
      have hx' := Finset.mem_Icc.mp (hsupport hx)
      rw [abs_of_nonneg (by omega)]
      refine hx'.2.trans ?_
      exact_mod_cast (show N ≤ B by exact Nat.le_mul_of_pos_left _ hb₀)
    have hboundB {x : ℤ} (hx : (|x| : ℝ) ≤ 2 * C * N) : |x| ≤ (B : ℤ) := by
      have hx' := hx.trans (mul_le_mul_of_nonneg_right hbC (Nat.cast_nonneg N))
      exact_mod_cast (show (|x| : ℝ) ≤ (B : ℝ) by exact_mod_cast hx')
    let q := Int.castAddHom (ZMod m)
    let H' (j : Fin d) (i : I) := (H j i).map q
    let f' := BoxSpec.cyclicExtend m f.support f
    have hf' : ∀ x, ‖f' x‖ ≤ 1 := norm_cyclicExtend_le hfB hroom₀ hf
    have hH' (j : Fin d) (i : I) : H' j i ≠ 0 := by
      apply Multiset.card_pos.mp
      simpa [H'] using Multiset.card_pos.mpr (hH j i)
    have hη' : δ / M ≤ 𝔼 i, (CubeSpec.groupBox (fun j => H' j i) f').re := by
      have he (i : I) : (CubeSpec.groupBox (fun j => H' j i) f').re =
          (m : ℝ)⁻¹ * (CubeSpec.integerBox (fun j => H j i) f).re := by
        apply integerBox_re_transfer _ _ hfB _ (hroom d (le_max_left _ _))
        intro j x hx
        apply hboundB ((hbound j i x hx).trans ?_)
        exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
      simp_rw [he, ← Finset.mul_expect]
      have h := mul_le_mul_of_nonneg_left hη (by positivity : 0 ≤ (m : ℝ)⁻¹)
      convert h using 1
      dsimp [m]
      push_cast
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
      field_simp
    have hη₀ : 0 ≤ δ / (M : ℝ) := by positivity
    obtain ⟨k, t, hk, hkb, htb, j, α, β, hdist, hout⟩ :=
      hfinite (G := ZMod m) (I := I) H' f' hf' hH' (δ / M) hη₀ hη'
    refine ⟨k, t, hk, hkb, htb, j, α, β, hdist, ?_⟩
    let directions (i : Fin t → I) (v : Fin k) :=
      ConcatenationSpec.multisetDifference (H (j v) (i (α v))) (H (j v) (i (β v)))
    have he (i : Fin t → I) :
        (CubeSpec.groupBox (fun v => ConcatenationSpec.multisetDifference
          (H' (j v) (i (α v))) (H' (j v) (i (β v)))) f').re =
            (m : ℝ)⁻¹ * (CubeSpec.integerBox (directions i) f).re := by
      change (CubeSpec.groupBox (fun v => ConcatenationSpec.multisetDifference
        ((H (j v) (i (α v))).map q) ((H (j v) (i (β v))).map q)) f').re = _
      simp_rw [← map_difference q]
      apply integerBox_re_transfer _ _ hfB _ (hroom k (hkb.trans (le_max_right _ _)))
      intro v x hx
      exact hboundB (by simpa only [mul_assoc] using difference_bound (hbound (j v) _) (hbound (j v) _) hx)
    simp_rw [he, ← Finset.mul_expect] at hout
    have hh := mul_le_mul_of_nonneg_left hout (by positivity : 0 ≤ (m : ℝ))
    have hmc : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hmc, one_mul] at hh
    convert hh using 1
    simp only [m, Nat.cast_mul, div_pow]
    ring

private theorem box_append_average {n m : ℕ} {G : Type*} [Fintype G] [AddCommGroup G]
    (K : Fin n → Multiset G) (L : Fin m → Multiset G) (f : G → ℂ) :
    CubeSpec.groupBox (Fin.append K L) f =
      𝔼 l : (∀ i, Draw (L i) × Draw (L i)),
        CubeSpec.groupBox K (derivative (shift (fun i => drawValue (L i)) l) f) := by
  change CubeSpec.groupBoxMixed (Fin.append K L) (fun _ => f) = _
  rw [← box_eq_groupBoxMixed (Fin.append K L) (fun _ => f)]
  change (𝔼 k : (∀ i, Draw (Fin.append K L i) × Draw (Fin.append K L i)), 𝔼 x,
    derivative (shift (fun i => drawValue (Fin.append K L i)) k) f x) = _
  rw [box_append, Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro l _
  unfold CubeSpec.groupBox
  rw [← box_eq_groupBoxMixed K]
  change (𝔼 k, 𝔼 x, derivative (Sum.elim (shift (fun i => drawValue (K i)) k)
    (shift (fun i => drawValue (L i)) l)) f x) = _
  simp_rw [derivative_sum]
  rfl

/-- Average the one-index duplication over all draws in the directions independent of that
index. These draws are held fixed while taking derivatives and applying duplication. -/
private theorem duplication_with_fixed_directions {G I : Type*} [Fintype G] [AddCommGroup G]
    [Fintype I] [Nonempty I] {a b : ℕ} (K : I → Fin a → Multiset G)
    (H : I → Multiset G) (P : Fin b → Multiset G) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hK : ∀ i j, K i j ≠ 0) (hH : ∀ i, H i ≠ 0)
    (hP : ∀ i, P i ≠ 0) (η : ℝ) (hη : 0 ≤ η)
    (hm : η ≤ 𝔼 i, (CubeSpec.groupBox (Fin.append (Fin.snoc (K i) (H i)) P) f).re) :
    η ^ (2 ^ (2 * a + 1) : ℕ) ≤ 𝔼 p : I × I,
      (CubeSpec.groupBox (Fin.append (Fin.snoc (Fin.append (K p.1) (K p.2))
        (ConcatenationSpec.multisetDifference (H p.2) (H p.1))) P) f).re := by
  let p (l : ∀ i, Draw (P i) × Draw (P i)) := derivative (shift (fun i => drawValue (P i)) l) f
  have hp l x : ‖p l x‖ ≤ 1 := norm_corners_le _ _ _ (fun _ => hf)
  let u l := 𝔼 i, (CubeSpec.groupBox (Fin.snoc (K i) (H i)) (p l)).re
  have hu l : 0 ≤ u l := by
    apply Finset.expect_nonneg
    intro i _
    apply (Box.groupBox_nonneg _ _ (Nat.zero_lt_succ _) ?_).2
    intro j
    induction j using Fin.lastCases with
    | last => simpa using hH i
    | cast j => simpa using hK i j
  have hh l := duplication K H (p l) (hp l) hK hH (u l) (hu l) le_rfl
  have (i : Fin b) : Nonempty (Draw (P i)) := by
    apply Fin.pos_iff_nonempty.mp
    simpa only [Multiset.length_toList] using Multiset.card_pos.mpr (hP i)
  simp_rw [box_append_average, expect_re] at hm ⊢
  rw [Finset.expect_comm] at hm ⊢
  exact ((pow_le_pow_left₀ hη hm _).trans (expect_pow_le u hu _)).trans
    (Finset.expect_le_expect fun l _ => hh l)

private def multisetBox {V G : Type*} [Fintype V] [Fintype G] [AddCommGroup G]
    (H : V → Multiset G) (f : G → ℂ) : ℂ := by
  classical
  exact box (fun i => drawValue (H i)) (fun _ => f)

private theorem multisetBox_reindex {V W G : Type*} [Fintype V] [Fintype W] [Fintype G]
    [AddCommGroup G] (e : V ≃ W) (H : W → Multiset G) (f : G → ℂ) :
    multisetBox (H ∘ e) f = multisetBox H f := by
  classical
  exact box_reindex e (fun i => drawValue (H i)) (fun _ => f)

private theorem multisetBox_fin {n : ℕ} {G : Type*} [Fintype G] [AddCommGroup G]
    (H : Fin n → Multiset G) (f : G → ℂ) :
    multisetBox H f = CubeSpec.groupBox H f := by
  let B (de : DecidableEq (Fin n)) :=
    @box (Fin n) G _ de _ _ (fun i => Draw (H i)) _ (fun i => drawValue (H i)) (fun _ => f)
  have h : B (Classical.decEq _) = B inferInstance := congrArg B (Subsingleton.elim _ _)
  exact h.trans (box_eq_groupBoxMixed H (fun _ => f))

private theorem multisetBox_norm_le_one {V G : Type*} [Fintype V] [Fintype G] [AddCommGroup G]
    (H : V → Multiset G) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖multisetBox H f‖ ≤ 1 := by
  classical
  exact box_norm_le_one (fun i => drawValue (H i)) (fun _ => f) (fun _ => hf)

private def PairDirection (d : ℕ) (U : Type) :=
  Fin d × {p : U × U // p.1 ≠ p.2}

/-- A state of the binary iteration. Each label has a finite set of unresolved original
directions, and each resolved direction is an edge between distinct label slots. -/
private structure Directions (d : ℕ) where
  Label : Type
  Resolved : Type
  labelFintype : Fintype Label
  resolvedFintype : Fintype Resolved
  pending : Label → Finset (Fin d)
  edge : Resolved → PairDirection d Label

attribute [instance] Directions.labelFintype Directions.resolvedFintype

private abbrev Directions.Coord {d : ℕ} (D : Directions d) :=
  (Σ i : D.Label, ↥(D.pending i)) ⊕ D.Resolved

private def Directions.count {d : ℕ} (D : Directions d) :=
  Fintype.card D.Coord

/-- The number of splits still needed. A slot with r unresolved directions contributes
the number of internal nodes in a perfect binary tree of depth r. -/
private def Directions.rank {d : ℕ} (D : Directions d) :=
  ∑ i : D.Label, (2 ^ (D.pending i).card - 1 : ℕ)

private def PairDirection.eval {d : ℕ} {U G : Type} {I : Type*} [Sub G]
    (p : PairDirection d U) (H : Fin d → I → Multiset G) (i : U → I) : Multiset G :=
  ConcatenationSpec.multisetDifference (H p.1 (i p.2.1.1)) (H p.1 (i p.2.1.2))

private def Directions.eval {d : ℕ} {G : Type} {I : Type*} [Sub G]
    (D : Directions d) (H : Fin d → I → Multiset G) (i : D.Label → I) (v : D.Coord) :
    Multiset G :=
  match v with
  | Sum.inl ⟨k,j⟩ => H j (i k)
  | Sum.inr r => (D.edge r).eval H i

private def Directions.mean {d : ℕ} {G : Type} {I : Type*} [Fintype I]
    [Fintype G] [AddCommGroup G] (D : Directions d)
    (H : Fin d → I → Multiset G) (f : G → ℂ) : ℝ := by
  classical
  exact 𝔼 i : D.Label → I, (multisetBox (D.eval H i) f).re

private theorem Directions.mean_le_one {d : ℕ} {G : Type} {I : Type*} [Fintype I] [Nonempty I]
    [Fintype G] [AddCommGroup G] (D : Directions d)
    (H : Fin d → I → Multiset G) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) : D.mean H f ≤ 1 := by
  classical
  apply Finset.expect_le Finset.univ_nonempty
  intro i _
  exact (Complex.re_le_norm _).trans (multisetBox_norm_le_one _ f hf)

private def splitLabelEquiv {U : Type} [DecidableEq U] (i : U) :
    ({v : U // v ≠ i} ⊕ Unit) ≃ U where
  toFun := Sum.elim Subtype.val (fun _ => i)
  invFun v := if hv : v = i then .inr () else .inl ⟨v,hv⟩
  left_inv v := by
    rcases v with (⟨v,hv⟩ | ⟨⟩)
    · simp [hv]
    · simp
  right_inv v := by by_cases hv : v = i <;> simp [hv]

private def splitPendingEquiv {d : ℕ} {s : Finset (Fin d)} (j : s) :
    (↥(s.erase j) ⊕ Unit) ≃ ↥s where
  toFun := Sum.elim (fun a => ⟨a, Finset.mem_of_mem_erase a.2⟩) (fun _ => j)
  invFun a := if h : (a : Fin d) = j then .inr () else .inl ⟨a, Finset.mem_erase.mpr ⟨h,a.2⟩⟩
  left_inv a := by
    rcases a with (⟨a,ha⟩ | ⟨⟩)
    · simp [Finset.mem_erase.mp ha |>.1]
    · simp
  right_inv a := by
    by_cases h : (a : Fin d) = j
    · simpa [h] using (Subtype.ext h).symm
    · simp [h]

private abbrev Other {d : ℕ} (D : Directions d) (i : D.Label) := {v : D.Label // v ≠ i}

private abbrev FixedCoord {d : ℕ} (D : Directions d) (i : D.Label) :=
  Σ v : Other D i, ↥(D.pending v)

private abbrev ActiveCoord {d : ℕ} (D : Directions d) (i : D.Label) (j : D.pending i) :=
  ↥((D.pending i).erase j) ⊕ D.Resolved

private def copyLabel {d : ℕ} (D : Directions d) (i : D.Label) (b : Unit ⊕ Unit) :
    D.Label ↪ Other D i ⊕ (Unit ⊕ Unit) := by
  classical
  refine ⟨Sum.elim Sum.inl (fun _ => Sum.inr b) ∘ (splitLabelEquiv i).symm, ?_⟩
  apply Function.Injective.comp _ (splitLabelEquiv i).symm.injective
  intro a c h
  rcases a with (a | ⟨⟩) <;> rcases c with (c | ⟨⟩) <;> simp_all

private def PairDirection.map {d : ℕ} {U W : Type} (q : U ↪ W)
    (e : PairDirection d U) : PairDirection d W :=
  (e.1, ⟨(q e.2.1.1, q e.2.1.2), fun h => e.2.2 (q.injective h)⟩)

private def Directions.split {d : ℕ} (D : Directions d) (i : D.Label)
    (j : D.pending i) : Directions d := by
  classical
  exact
    { Label := Other D i ⊕ (Unit ⊕ Unit)
      Resolved := (D.Resolved ⊕ D.Resolved) ⊕ Unit
      labelFintype := inferInstance
      resolvedFintype := inferInstance
      pending := Sum.elim (fun v => D.pending v) (fun _ => (D.pending i).erase j)
      edge := Sum.elim (Sum.elim
        (fun e => (D.edge e).map (copyLabel D i (.inl ())))
        (fun e => (D.edge e).map (copyLabel D i (.inr ()))))
        (fun _ => (j, ⟨(.inr (.inr ()), .inr (.inl ())), by simp⟩)) }

private def oldPendingEquiv {d : ℕ} (D : Directions d) (i : D.Label) :
    (FixedCoord D i ⊕ ↥(D.pending i)) ≃ (Σ v : D.Label, ↥(D.pending v)) := by
  classical
  refine
    { toFun := fun v => match v with
        | .inl ⟨k,b⟩ => ⟨k,b⟩
        | .inr b => ⟨i,b⟩
      invFun := fun ⟨k,b⟩ =>
        if hk : k = i then .inr (hk ▸ b) else .inl ⟨⟨k,hk⟩,b⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro (⟨⟨k,hk⟩,b⟩|b)
    · simp [hk]
    · simp
  · rintro ⟨k,b⟩
    by_cases hk : k = i
    · subst k
      simp
    · simp [hk]

private def oldOrder (A R P : Type) : ((A ⊕ R) ⊕ Unit) ⊕ P ≃ (P ⊕ (A ⊕ Unit)) ⊕ R where
  toFun
    | .inl (.inl (.inl a)) => .inl (.inr (.inl a))
    | .inl (.inl (.inr r)) => .inr r
    | .inl (.inr u) => .inl (.inr (.inr u))
    | .inr p => .inl (.inl p)
  invFun
    | .inl (.inl p) => .inr p
    | .inl (.inr (.inl a)) => .inl (.inl (.inl a))
    | .inl (.inr (.inr u)) => .inl (.inr u)
    | .inr r => .inl (.inl (.inr r))
  left_inv := by rintro (((a|r)|u)|p) <;> rfl
  right_inv := by rintro ((p|(a|u))|r) <;> rfl

private def oldCoordEquiv {d : ℕ} (D : Directions d) (i : D.Label) (j : D.pending i) :
    ((ActiveCoord D i j ⊕ Unit) ⊕ FixedCoord D i) ≃ D.Coord :=
  (oldOrder _ _ _).trans
    ((((Equiv.refl _).sumCongr (splitPendingEquiv j)).trans
      (oldPendingEquiv D i)).sumCongr (Equiv.refl _))

private def newPendingEquiv {d : ℕ} (D : Directions d) (i : D.Label) (j : D.pending i) :
    (FixedCoord D i ⊕ (↥((D.pending i).erase j) ⊕ ↥((D.pending i).erase j))) ≃
      (Σ v : (D.split i j).Label, ↥((D.split i j).pending v)) where
  toFun
    | .inl ⟨k,b⟩ => ⟨.inl k,b⟩
    | .inr (.inl a) => ⟨.inr (.inl ()),a⟩
    | .inr (.inr a) => ⟨.inr (.inr ()),a⟩
  invFun
    | ⟨.inl k,b⟩ => .inl ⟨k,b⟩
    | ⟨.inr (.inl ()),a⟩ => .inr (.inl a)
    | ⟨.inr (.inr ()),a⟩ => .inr (.inr a)
  left_inv := by rintro (⟨k,b⟩|(a|a)) <;> rfl
  right_inv := by
    rintro ⟨k,b⟩
    rcases k with (k|(⟨⟩|⟨⟩)) <;> rfl

private def newOrder (A R P : Type) :
    (((A ⊕ R) ⊕ (A ⊕ R)) ⊕ Unit) ⊕ P ≃ (P ⊕ (A ⊕ A)) ⊕ ((R ⊕ R) ⊕ Unit) where
  toFun
    | .inl (.inl (.inl (.inl a))) => .inl (.inr (.inl a))
    | .inl (.inl (.inl (.inr r))) => .inr (.inl (.inl r))
    | .inl (.inl (.inr (.inl a))) => .inl (.inr (.inr a))
    | .inl (.inl (.inr (.inr r))) => .inr (.inl (.inr r))
    | .inl (.inr u) => .inr (.inr u)
    | .inr p => .inl (.inl p)
  invFun
    | .inl (.inl p) => .inr p
    | .inl (.inr (.inl a)) => .inl (.inl (.inl (.inl a)))
    | .inl (.inr (.inr a)) => .inl (.inl (.inr (.inl a)))
    | .inr (.inl (.inl r)) => .inl (.inl (.inl (.inr r)))
    | .inr (.inl (.inr r)) => .inl (.inl (.inr (.inr r)))
    | .inr (.inr u) => .inl (.inr u)
  left_inv := by rintro ((((a|r)|(b|s))|u)|p) <;> rfl
  right_inv := by rintro ((p|(a|b))|((r|s)|u)) <;> rfl

private def newCoordEquiv {d : ℕ} (D : Directions d) (i : D.Label) (j : D.pending i) :
    (((ActiveCoord D i j ⊕ ActiveCoord D i j) ⊕ Unit) ⊕ FixedCoord D i) ≃
      (D.split i j).Coord :=
  (newOrder _ _ _).trans ((newPendingEquiv D i j).sumCongr (Equiv.refl _))

private def sumSnocFin (A : Type) [Fintype A] : (A ⊕ Unit) ≃ Fin (Fintype.card A + 1) :=
  ((Fintype.equivFin A).sumCongr (Equiv.refl Unit)).trans (finSumUnitEquiv _)

private def sumAppendFin (A B : Type) [Fintype A] [Fintype B] :
    (A ⊕ B) ≃ Fin (Fintype.card A + Fintype.card B) :=
  ((Fintype.equivFin A).sumCongr (Fintype.equivFin B)).trans finSumFinEquiv

private def withLast {A G : Type} (K : A → Multiset G) (H : Multiset G) :
    A ⊕ Unit → Multiset G := Sum.elim K (fun _ => H)

private theorem multisetBox_eq_fin_of {V G : Type} [Fintype V] [Fintype G] [AddCommGroup G]
    {n : ℕ} (e : V ≃ Fin n) (M : V → Multiset G) (K : Fin n → Multiset G) (f : G → ℂ)
    (he : ∀ v, M v = K (e v)) :
    multisetBox M f = CubeSpec.groupBox K f :=
  calc
    multisetBox M f = multisetBox (K ∘ e) f := by rw [show M = K ∘ e from funext he]
    _ = _ := (multisetBox_reindex e K f).trans (multisetBox_fin K f)

private theorem duplication_arbitrary_coordinates {A P G : Type} {I : Type*} [Fintype A] [Fintype P]
    [Fintype I] [Nonempty I] [Fintype G] [AddCommGroup G] (K : I → A → Multiset G)
    (H : I → Multiset G) (L : P → Multiset G) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hK : ∀ i v, K i v ≠ 0) (hH : ∀ i, H i ≠ 0)
    (hL : ∀ v, L v ≠ 0) (η : ℝ) (hη : 0 ≤ η)
    (hm : η ≤ 𝔼 i, (multisetBox (Sum.elim (withLast (K i) (H i)) L) f).re) :
    η ^ (2 ^ (2 * Fintype.card A + 1) : ℕ) ≤ 𝔼 p : I × I,
      (multisetBox (Sum.elim (withLast (Sum.elim (K p.1) (K p.2))
        (ConcatenationSpec.multisetDifference (H p.2) (H p.1))) L) f).re := by
  let K' (i : I) := K i ∘ (Fintype.equivFin A).symm
  let L' := L ∘ (Fintype.equivFin P).symm
  let e := ((sumSnocFin A).sumCongr (Fintype.equivFin P)).trans finSumFinEquiv
  have h₁ (i : I) :
      multisetBox (Sum.elim (withLast (K i) (H i)) L) f =
        CubeSpec.groupBox (Fin.append (Fin.snoc (K' i) (H i)) L') f := by
    apply multisetBox_eq_fin_of e
    rintro ((a|b)|v)
    · simp [e, sumSnocFin, withLast, K', finSumFinEquiv_apply_left, finSumUnit_left]
    · simp [e, sumSnocFin, withLast, finSumFinEquiv_apply_left, finSumUnit_right]
    · simp [e, L', finSumFinEquiv_apply_right]
  let z := ((sumAppendFin A A).sumCongr (Equiv.refl Unit)).trans (finSumUnitEquiv _)
  let e' := (z.sumCongr (Fintype.equivFin P)).trans finSumFinEquiv
  have h₂ (p : I × I) :
      multisetBox (Sum.elim (withLast (Sum.elim (K p.1) (K p.2))
        (ConcatenationSpec.multisetDifference (H p.2) (H p.1))) L) f =
        CubeSpec.groupBox (Fin.append (Fin.snoc (Fin.append (K' p.1) (K' p.2))
          (ConcatenationSpec.multisetDifference (H p.2) (H p.1))) L') f := by
    apply multisetBox_eq_fin_of e'
    rintro (((a|b)|u)|v)
    · simp [e', z, sumAppendFin, withLast, K', finSumFinEquiv_apply_left, finSumUnit_left]
    · simp [e', z, sumAppendFin, withLast, K', finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, finSumUnit_left, -Fin.natAdd_eq_addNat, -Fin.castSucc_natAdd]
    · simp [e', z, withLast, finSumFinEquiv_apply_left, finSumUnit_right]
    · simp [e', L', finSumFinEquiv_apply_right]
  simp_rw [h₁] at hm
  simp_rw [h₂]
  exact duplication_with_fixed_directions K' H L' f hf (fun i v => hK i _)
    hH (fun v => hL _) η hη hm

private def labelAssignments {U : Type} {I : Type*} (i : U) : (({v : U // v ≠ i} → I) × I) ≃ (U → I) := by
  classical
  exact ((Equiv.refl _).prodCongr (Equiv.piUnique (fun _ : Unit => I)).symm).trans
    ((Equiv.sumPiEquivProdPi (fun _ : {v : U // v ≠ i} ⊕ Unit => I)).symm.trans
      (Equiv.arrowCongr (splitLabelEquiv i) (Equiv.refl I)))

private theorem labelAssignments_other {U : Type} {I : Type*} {i : U} (v : {v : U // v ≠ i})
    (x : {v : U // v ≠ i} → I) (y : I) : labelAssignments i (x,y) v = x v := by
  simp [labelAssignments, splitLabelEquiv, v.2]

private theorem labelAssignments_selected {U : Type} {I : Type*} (i : U)
    (x : {v : U // v ≠ i} → I) (y : I) : labelAssignments i (x,y) i = y := by
  simp [labelAssignments, splitLabelEquiv]

private def forkAssignments {d : ℕ} (D : Directions d) (i : D.Label) (j : D.pending i)
    {I : Type*} : ((Other D i → I) × (I × I)) ≃ ((D.split i j).Label → I) where
  toFun p := Sum.elim p.1 (Sum.elim (fun _ => p.2.1) (fun _ => p.2.2))
  invFun q := (fun k => q (.inl k), q (.inr (.inl ())), q (.inr (.inr ())))
  left_inv _ := rfl
  right_inv q := by
    funext k
    rcases k with (k|(⟨⟩|⟨⟩)) <;> rfl

private theorem forkAssignments_copy {d : ℕ} (D : Directions d) (i : D.Label) (j : D.pending i)
    {I : Type*} (p : (Other D i → I) × (I × I)) (b : Unit ⊕ Unit) (v : D.Label) :
    forkAssignments D i j p (copyLabel D i b v) =
      labelAssignments i (p.1, Sum.elim (fun _ => p.2.1) (fun _ => p.2.2) b) v := by
  classical
  by_cases hv : v = i
  · subst v
    rcases b with (⟨⟩|⟨⟩) <;> simp [copyLabel, splitLabelEquiv, forkAssignments,
      labelAssignments_selected] <;> rfl
  · rcases b with (⟨⟩|⟨⟩) <;> simp [copyLabel, splitLabelEquiv, hv, forkAssignments,
      labelAssignments_other ⟨v,hv⟩] <;> rfl

private def fixedDirections {d : ℕ} {G : Type} {I : Type*} (D : Directions d) (i : D.Label)
    (H : Fin d → I → Multiset G) (x : Other D i → I) (v : FixedCoord D i) : Multiset G :=
  H v.2 (x v.1)

private def activeDirections {d : ℕ} {G : Type} {I : Type*} [Sub G] (D : Directions d) (i : D.Label)
    (j : D.pending i) (H : Fin d → I → Multiset G) (x : Other D i → I)
    (y : I) (v : ActiveCoord D i j) : Multiset G :=
  match v with
  | .inl a => H a y
  | .inr e => (D.edge e).eval H (labelAssignments i (x,y))

private theorem oldCoord_eval {d : ℕ} {G : Type} {I : Type*} [Sub G]
    (D : Directions d) (i : D.Label) (j : D.pending i)
    (H : Fin d → I → Multiset G) (x : Other D i → I) (y : I) :
    D.eval H (labelAssignments i (x,y)) ∘ oldCoordEquiv D i j =
      Sum.elim (withLast (activeDirections D i j H x y) (H j y)) (fixedDirections D i H x) := by
  classical
  funext v
  rcases v with (((a|e)|⟨⟩)|⟨k,b⟩)
  · change H a (labelAssignments i (x,y) i) = H a y
    rw [labelAssignments_selected]
  · rfl
  · change H j (labelAssignments i (x,y) i) = H j y
    rw [labelAssignments_selected]
  · change H b (labelAssignments i (x,y) k) = H b (x k)
    rw [labelAssignments_other]

private theorem newCoord_eval {d : ℕ} {G : Type} {I : Type*} [Sub G]
    (D : Directions d) (i : D.Label) (j : D.pending i)
    (H : Fin d → I → Multiset G) (x : Other D i → I) (p : I × I) :
    (D.split i j).eval H (forkAssignments D i j (x,p)) ∘ newCoordEquiv D i j =
      Sum.elim (withLast (Sum.elim (activeDirections D i j H x p.1) (activeDirections D i j H x p.2))
        (ConcatenationSpec.multisetDifference (H j p.2) (H j p.1))) (fixedDirections D i H x) := by
  funext v
  rcases v with ((((a|e)|(b|r))|⟨⟩)|⟨k,c⟩)
  · rfl
  · change ((D.edge e).map (copyLabel D i (.inl ()))).eval H (forkAssignments D i j (x,p)) =
      (D.edge e).eval H (labelAssignments i (x,p.1))
    simp [PairDirection.eval, PairDirection.map, forkAssignments_copy]
  · rfl
  · change ((D.edge r).map (copyLabel D i (.inr ()))).eval H (forkAssignments D i j (x,p)) =
      (D.edge r).eval H (labelAssignments i (x,p.2))
    simp [PairDirection.eval, PairDirection.map, forkAssignments_copy]
  · rfl
  · rfl

private theorem multisetBox_nonneg {V G : Type} [Fintype V] [Nonempty V]
    [Fintype G] [AddCommGroup G] (K : V → Multiset G) (hK : ∀ v, K v ≠ 0) (f : G → ℂ) :
    0 ≤ (multisetBox K f).re := by
  let e := Fintype.equivFin V
  have he := multisetBox_eq_fin_of e K (K ∘ e.symm) f (fun v => by simp [e])
  rw [he]
  exact (Box.groupBox_nonneg _ f Fintype.card_pos fun j => hK _).2

private theorem Directions.split_mean {d : ℕ} {G : Type} {I : Type*} [Fintype G] [AddCommGroup G]
    [Fintype I] [Nonempty I] (D : Directions d) (i : D.Label) (j : D.pending i)
    (H : Fin d → I → Multiset G) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hH : ∀ j i, H j i ≠ 0) (η : ℝ) (hη : 0 ≤ η)
    (hm : η ≤ D.mean H f) :
    η ^ (2 ^ (2 * Fintype.card (ActiveCoord D i j) + 1) : ℕ) ≤ (D.split i j).mean H f := by
  classical
  let old (x : Other D i → I) (y : I) :=
    Sum.elim (withLast (activeDirections D i j H x y) (H j y)) (fixedDirections D i H x)
  let new (x : Other D i → I) (p : I × I) :=
    Sum.elim (withLast (Sum.elim (activeDirections D i j H x p.1) (activeDirections D i j H x p.2))
      (ConcatenationSpec.multisetDifference (H j p.2) (H j p.1))) (fixedDirections D i H x)
  let u (x : Other D i → I) := 𝔼 y, (multisetBox (old x y) f).re
  have hu (x : Other D i → I) : 0 ≤ u x := by
    apply Finset.expect_nonneg
    intro y _
    have h : Nonempty ((ActiveCoord D i j ⊕ Unit) ⊕ FixedCoord D i) :=
      ⟨.inl (.inr ())⟩
    apply multisetBox_nonneg
    rintro (((a|e)|v)|⟨k,b⟩)
    · exact hH _ _
    · exact difference_nonempty (hH _ _) (hH _ _)
    · exact hH _ _
    · exact hH _ _
  have h₁ : D.mean H f = 𝔼 x, u x := by
    unfold Directions.mean
    rw [← expect_prod (fun x y => (multisetBox (old x y) f).re)]
    symm
    apply Fintype.expect_equiv (labelAssignments i)
    intro p
    congr 1
    rw [← multisetBox_reindex (oldCoordEquiv D i j)]
    congr 1
    exact (oldCoord_eval D i j H p.1 p.2).symm
  have h₂ : (D.split i j).mean H f = 𝔼 x, 𝔼 p, (multisetBox (new x p) f).re := by
    unfold Directions.mean
    rw [← expect_prod (fun x p => (multisetBox (new x p) f).re)]
    symm
    apply Fintype.expect_equiv (forkAssignments D i j)
    intro p
    congr 1
    rw [← multisetBox_reindex (newCoordEquiv D i j)]
    congr 1
    exact (newCoord_eval D i j H p.1 p.2).symm
  rw [h₁] at hm
  rw [h₂]
  refine ((pow_le_pow_left₀ hη hm _).trans (expect_pow_le u hu _)).trans ?_
  apply Finset.expect_le_expect
  intro x _
  apply duplication_arbitrary_coordinates (activeDirections D i j H x)
    (fun y => H j y) (fixedDirections D i H x) f hf _ (hH j) _ (u x) (hu x) le_rfl
  · intro y v
    rcases v with (a|e)
    · exact hH _ _
    · exact difference_nonempty (hH _ _) (hH _ _)
  · intro v
    exact hH _ _

private theorem Directions.count_split_bounds {d : ℕ} (D : Directions d) (i : D.Label)
    (j : D.pending i) :
    0 < (D.split i j).count ∧ (D.split i j).count ≤ 2 * D.count ∧
      Fintype.card (ActiveCoord D i j) ≤ D.count := by
  classical
  unfold Directions.count
  rw [← Fintype.card_congr (oldCoordEquiv D i j), ← Fintype.card_congr (newCoordEquiv D i j)]
  simp only [Fintype.card_sum, Fintype.card_unit]
  omega

private theorem Directions.split_card_label {d : ℕ} (D : Directions d) (i : D.Label)
    (j : D.pending i) :
    Fintype.card (D.split i j).Label = Fintype.card D.Label + 1 := by
  classical
  rw [← Fintype.card_congr (splitLabelEquiv i)]
  change Fintype.card (Other D i ⊕ (Unit ⊕ Unit)) =
    Fintype.card (Other D i ⊕ Unit) + 1
  simp [Nat.add_assoc]

private theorem Directions.rank_split {d : ℕ} (D : Directions d) (i : D.Label)
    (j : D.pending i) : (D.split i j).rank + 1 = D.rank := by
  classical
  let S := ∑ v : Other D i, (2 ^ (D.pending v).card - 1 : ℕ)
  have h₁ : D.rank = S + (2 ^ (D.pending i).card - 1) := by
    unfold Directions.rank
    rw [← Fintype.sum_equiv (splitLabelEquiv i)
      (fun v => (2 ^ (D.pending (splitLabelEquiv i v)).card - 1 : ℕ)) _ (fun _ => rfl)]
    simp [Fintype.sum_sum_type, splitLabelEquiv, S]
  have h₂ : (D.split i j).rank = S + (2 ^ ((D.pending i).erase j).card - 1) +
      (2 ^ ((D.pending i).erase j).card - 1) := by
    unfold Directions.rank
    change (∑ v : Other D i ⊕ (Unit ⊕ Unit),
      (2 ^ (Sum.elim (fun k : Other D i => D.pending k) (fun _ : Unit ⊕ Unit => (D.pending i).erase j)
        v).card - 1 : ℕ)) = _
    simp [Fintype.sum_sum_type, S, Nat.add_assoc, two_mul]
  rw [h₁, h₂, Finset.card_erase_of_mem j.2]
  have hn : (D.pending i).card = (D.pending i).card - 1 + 1 := by
    have := Finset.card_pos.mpr ⟨j.val, j.2⟩
    omega
  conv_rhs => rw [hn, pow_succ]
  have hpos : 0 < (2 : ℕ) ^ ((D.pending i).card - 1) := by positivity
  omega

private theorem Directions.pending_empty_of_rank_zero {d : ℕ} (D : Directions d)
    (h : D.rank = 0) : ∀ i, D.pending i = ∅ := by
  intro i
  by_contra hne
  have hp : 0 < (D.pending i).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hlt : 1 < (2 : ℕ) ^ (D.pending i).card := one_lt_pow₀ (by decide) hp.ne'
  have hle : 2 ^ (D.pending i).card - 1 ≤ D.rank := by
    classical
    unfold Directions.rank
    exact Finset.single_le_sum (f := fun i => 2 ^ (D.pending i).card - 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private theorem Directions.resolve {d : ℕ} {G : Type} {I : Type*} [Fintype I] [Nonempty I]
    [Fintype G] [AddCommGroup G] (H : Fin d → I → Multiset G) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hH : ∀ j i, H j i ≠ 0) (cap fuel : ℕ)
    (D : Directions d) (hcount : 0 < D.count)
    (hcap : 2 ^ fuel * D.count ≤ cap) (hrank : D.rank ≤ fuel)
    (η : ℝ) (hη : 0 ≤ η) (hm : η ≤ D.mean H f) :
    ∃ E : Directions d, (∀ i, E.pending i = ∅) ∧ 0 < E.count ∧ E.count ≤ cap ∧
      Fintype.card E.Label ≤ Fintype.card D.Label + fuel ∧
      η ^ ((2 ^ (2 * cap + 1)) ^ fuel : ℕ) ≤ E.mean H f := by
  classical
  induction fuel generalizing D η with
  | zero =>
    exact ⟨D, D.pending_empty_of_rank_zero (by omega), hcount, by simpa using hcap,
      by simp, by simpa using hm⟩
  | succ fuel ih =>
    have hpow : 0 < (2 : ℕ) ^ (2 * cap + 1) := by positivity
    have hη₁ := hm.trans (D.mean_le_one H f hf)
    have hDcap : D.count ≤ cap :=
      (Nat.le_mul_of_pos_left _ (by positivity)).trans hcap
    by_cases hz : D.rank = 0
    · refine ⟨D, D.pending_empty_of_rank_zero hz, hcount, hDcap, by omega, ?_⟩
      exact (pow_le_pow_of_le_one hη hη₁ (Nat.succ_le_of_lt (pow_pos hpow _))).trans
        (by simpa using hm)
    · obtain ⟨i, hi⟩ : ∃ i, (D.pending i).Nonempty := by
        by_contra! he
        apply hz
        unfold Directions.rank
        simp [he]
      let j : D.pending i := ⟨hi.choose, hi.choose_spec⟩
      let E := D.split i j
      have hE := D.count_split_bounds i j
      have hErank : E.rank ≤ fuel := by
        have h := D.rank_split i j
        change E.rank + 1 = D.rank at h
        omega
      have hEcap : 2 ^ fuel * E.count ≤ cap := by
        calc
          _ ≤ 2 ^ fuel * (2 * D.count) := Nat.mul_le_mul_left _ hE.2.1
          _ = 2 ^ (fuel + 1) * D.count := by rw [pow_succ, mul_assoc]
          _ ≤ _ := hcap
      have hexp : (2 : ℕ) ^ (2 * Fintype.card (ActiveCoord D i j) + 1) ≤
          2 ^ (2 * cap + 1) := by
        exact Nat.pow_le_pow_right (by decide) (by have := hE.2.2.trans hDcap; omega)
      have hstep := (pow_le_pow_of_le_one hη hη₁ hexp).trans (D.split_mean i j H f hf hH η hη hm)
      obtain ⟨F, hF, hFpos, hFcap, hFlabel, hFmean⟩ :=
        ih E hE.1 hEcap hErank _ (pow_nonneg hη _) hstep
      refine ⟨F, hF, hFpos, hFcap, ?_, ?_⟩
      · change Fintype.card F.Label ≤ Fintype.card (D.split i j).Label + fuel at hFlabel
        rw [D.split_card_label i j] at hFlabel
        omega
      · rwa [← pow_mul, ← pow_succ'] at hFmean

private def initialDirections (d : ℕ) : Directions d where
  Label := Unit
  Resolved := Empty
  labelFintype := inferInstance
  resolvedFintype := inferInstance
  pending _ := Finset.univ
  edge := Empty.elim

private def initialCoordEquiv (d : ℕ) : (initialDirections d).Coord ≃ Fin d where
  toFun
    | .inl ⟨_, j⟩ => j.val
    | .inr v => Empty.elim v
  invFun j := .inl ⟨(), ⟨j, Finset.mem_univ _⟩⟩
  left_inv := by rintro (⟨⟨⟩,j⟩|v); · rfl
                 exact Empty.elim v
  right_inv _ := rfl

private theorem initial_mean {G : Type} {I : Type*} [Fintype I] [Fintype G] [AddCommGroup G]
    {d : ℕ} (H : Fin d → I → Multiset G) (f : G → ℂ) :
    (initialDirections d).mean H f = 𝔼 i, (CubeSpec.groupBox (fun j => H j i) f).re := by
  classical
  unfold Directions.mean
  let e : ((initialDirections d).Label → I) ≃ I := Equiv.piUnique (fun _ : Unit => I)
  apply Fintype.expect_equiv e
  intro q
  congr 1
  apply multisetBox_eq_fin_of (initialCoordEquiv d)
  rintro (⟨⟨⟩,j⟩|v)
  · rfl
  · exact Empty.elim v

private def terminalCoordEquiv {d : ℕ} (D : Directions d) (h : ∀ i, D.pending i = ∅) :
    D.Coord ≃ D.Resolved := by
  haveI : IsEmpty (Σ i : D.Label, ↥(D.pending i)) := ⟨fun ⟨i,j⟩ => by
    exact Finset.notMem_empty j.val (Eq.mp (congrArg (fun s => j.val ∈ s) (h i)) j.2)⟩
  exact Equiv.emptySum _ _

private theorem terminal_mean {G : Type} {I : Type*} [Fintype I] [Fintype G] [AddCommGroup G]
    {d : ℕ} (D : Directions d) (h : ∀ i, D.pending i = ∅)
    (H : Fin d → I → Multiset G) (f : G → ℂ) :
    ∃ (j : Fin D.count → Fin d)
      (α β : Fin D.count → Fin (Fintype.card D.Label)),
      (∀ t, α t ≠ β t) ∧
      D.mean H f = 𝔼 i : Fin (Fintype.card D.Label) → I, (CubeSpec.groupBox
        (fun t => ConcatenationSpec.multisetDifference (H (j t) (i (α t))) (H (j t) (i (β t)))) f).re := by
  classical
  let e := Fintype.equivFin D.Coord
  let q := Fintype.equivFin D.Label
  let edge t := D.edge (terminalCoordEquiv D h (e.symm t))
  refine ⟨fun t => (edge t).1, fun t => q (edge t).2.1.1, fun t => q (edge t).2.1.2,
    fun t h => (edge t).2.2 (q.injective h), ?_⟩
  unfold Directions.mean
  apply Fintype.expect_equiv (Equiv.arrowCongr q (Equiv.refl I))
  intro i
  congr 1
  apply multisetBox_eq_fin_of e
  rintro (⟨v,b⟩|v)
  · exact (Finset.notMem_empty b.val (Eq.mp (congrArg (fun s => b.val ∈ s) (h v)) b.2)).elim
  · simp [Directions.eval, PairDirection.eval, edge, terminalCoordEquiv, e, q]

private theorem finite_concatenation (d : ℕ) (hd : 0 < d) :
    ∃ bound power : ℕ, 2 ≤ bound ∧ 0 < power ∧ finiteConcatenation.{uIndex} d bound power := by
  classical
  let D := initialDirections d
  let fuel : ℕ := 2 ^ d - 1
  let cap : ℕ := 2 ^ fuel * d
  let bound : ℕ := max 2 (max cap (1 + fuel))
  let power : ℕ := (2 ^ (2 * cap + 1)) ^ fuel
  refine ⟨bound, power, le_max_left _ _, by dsimp [power]; positivity, ?_⟩
  intro G I _ _ _ _ H f hf hH η hη hm
  have hc : D.count = d := (Fintype.card_congr (initialCoordEquiv d)).trans (Fintype.card_fin d)
  have hr : D.rank = fuel := by
    change (∑ _ : Unit, (2 ^ (Finset.univ : Finset (Fin d)).card - 1 : ℕ)) = fuel
    simp [fuel]
  rw [← initial_mean H f] at hm
  obtain ⟨E, hE, hEpos, hEcap, hElabel, hEmean⟩ :=
    Directions.resolve H f hf hH cap fuel D (by simpa only [hc] using hd)
      (by rw [hc]) hr.le η hη hm
  obtain ⟨j, α, β, hdist, he⟩ := terminal_mean E hE H f
  rw [he] at hEmean
  refine ⟨E.count, Fintype.card E.Label, hEpos, ?_, ?_, j, α, β, hdist, hEmean⟩
  · exact hEcap.trans ((le_max_left _ _).trans (le_max_right _ _))
  · apply hElabel.trans
    have : Fintype.card D.Label = 1 := Fintype.card_unit
    rw [this]
    exact (le_max_right _ _).trans (le_max_right _ _)

theorem concatenation : ConcatenationSpec.concatenationStatement.{uIndex} :=
  finite_to_integer.{uIndex} finite_concatenation.{uIndex}

end

end LocalUniformity.Concatenation
