import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SignTest
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Characters
import Mathlib.Tactic.Linarith
noncomputable section
namespace GeoVolumeTwo.SignTest
open Toric
universe u v w

theorem extension : SignSpec.extension.{u,v,w} := by
  intro k _ M _ K _ _ V _ _ p S s hs
  constructor
  · rintro ⟨q,hq⟩ m hm
    let x : S := ⟨m, hs ▸ AddSubmonoid.subset_closure (show m ∈ (s : Set M) from hm)⟩
    rw [V.valuation_le_one_iff]
    have e := hq (AddMonoidAlgebra.single x 1)
    rw [inclusion_single] at e
    exact e ▸ (q (AddMonoidAlgebra.single x 1)).property
  intro h
  have hS (m : M) (hm : m ∈ S) : p (chi k m) ∈ V := by
    rw [← hs] at hm
    induction hm using AddSubmonoid.closure_induction with
    | mem x hx => exact (V.valuation_le_one_iff _).mp (h x hx)
    | zero => simp
    | add x y _ _ hx hy => rw [chi_add, map_mul]; exact V.mul_mem _ _ hx hy
  let F := p.comp (inclusion k S)
  have hF (a : MonoidRing k S) : F a ∈ V := by
    induction a using AddMonoidAlgebra.induction_on with
    | of m =>
      change p (inclusion k S (AddMonoidAlgebra.single m 1)) ∈ V
      rw [inclusion_single]
      exact hS m m.property
    | add x y hx hy => rw [map_add]; exact V.add_mem _ _ hx hy
    | smul r x hx =>
      rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply k V K]
      exact V.mul_mem _ _ (algebraMap k V r).property hx
  let q : MonoidRing k S →ₐ[k] V :=
    { toFun := fun a => ⟨F a, hF a⟩
      map_one' := Subtype.ext (map_one F)
      map_zero' := Subtype.ext (map_zero F)
      map_add' := fun a b => Subtype.ext (map_add F a b)
      map_mul' := fun a b => Subtype.ext (map_mul F a b)
      commutes' := fun r => Subtype.ext ((F.commutes r).trans
        (IsScalarTower.algebraMap_apply k V K r)) }
  exact ⟨q, fun _ => rfl⟩

variable {M : Type*} [AddCommGroup M] {G : Type*} [AddCommGroup G]
  [LinearOrder G] [IsOrderedAddMonoid G]

omit [AddCommGroup M] in
private lemma betweenBounds (A B : Finset M) (r : M → ℝ) (P : M → Prop)
    (h : ∀ x ∈ A, ∀ y ∈ B, r x ≤ r y ∧ (P x ∨ P y → r x < r y)) :
    ∃ t : ℝ, (∀ x ∈ A, r x ≤ t ∧ (P x → r x < t)) ∧
      (∀ y ∈ B, t ≤ r y ∧ (P y → t < r y)) := by
  by_cases ha : A.Nonempty
  · obtain ⟨a,ha,ma⟩ := A.exists_max_image r ha
    by_cases hb : B.Nonempty
    · obtain ⟨b,hb,mb⟩ := B.exists_min_image r hb
      refine ⟨(r a + r b)/2, ?_, ?_⟩
      · intro x hx
        obtain ⟨h₁,h₂⟩ := h x hx b hb
        constructor
        · linarith [ma x hx]
        · intro px; linarith [ma x hx, h₂ (.inl px)]
      · intro y hy
        obtain ⟨h₁,h₂⟩ := h a ha y hy
        constructor
        · linarith [mb y hy]
        · intro py; linarith [mb y hy, h₂ (.inr py)]
    · refine ⟨r a + 1, ?_, fun y hy => (hb ⟨y,hy⟩).elim⟩
      intro x hx; constructor <;> intros <;> linarith [ma x hx]
  · by_cases hb : B.Nonempty
    · obtain ⟨b,hb,mb⟩ := B.exists_min_image r hb
      refine ⟨r b - 1, fun x hx => (ha ⟨x,hx⟩).elim, ?_⟩
      intro y hy; constructor <;> intros <;> linarith [mb y hy]
    · exact ⟨0, fun x hx => (ha ⟨x,hx⟩).elim, fun y hy => (hb ⟨y,hy⟩).elim⟩

private def Good (f : M →+ G) (s : Finset M) (l : M →+ ℝ) : Prop :=
  ∀ x ∈ s, 0 ≤ l x ∧ (0 < f x → 0 < l x)

private def cancelCoord (c : M →+ ℤ) (x y : M) : M :=
  (-c y) • x + c x • y

private lemma restore (f : M →+ G) (s : Finset M) (c : M →+ ℤ)
    (l : M →+ ℝ)
    (hz : ∀ x ∈ s, c x = 0 → 0 ≤ l x ∧ (0 < f x → 0 < l x))
    (hp : ∀ x ∈ s, 0 < c x → ∀ y ∈ s, c y < 0 →
      0 ≤ l (cancelCoord c x y) ∧ (0 < f (cancelCoord c x y) → 0 < l (cancelCoord c x y)))
    (hs : ∀ x ∈ s, 0 ≤ f x) : ∃ l : M →+ ℝ, Good f s l := by
  let r := fun x => -l x / (c x : ℝ)
  let A := s.filter fun x => 0 < c x
  let B := s.filter fun x => c x < 0
  have hb : ∀ x ∈ A, ∀ y ∈ B, r x ≤ r y ∧ (0 < f x ∨ 0 < f y → r x < r y) := by
    intro x hx y hy
    obtain ⟨hx, cx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, cy⟩ := Finset.mem_filter.mp hy
    obtain ⟨h₁,h₂⟩ := hp x hx cx y hy cy
    have X : (0:ℝ) < c x := by exact_mod_cast cx
    have Y : (c y : ℝ) < 0 := by exact_mod_cast cy
    dsimp [r]
    rw [div_le_iff₀ X, div_mul_eq_mul_div, le_div_iff_of_neg Y,
        div_lt_iff₀ X, div_mul_eq_mul_div, lt_div_iff_of_neg Y]
    constructor
    · simp only [cancelCoord, map_add, map_zsmul, zsmul_eq_mul, Int.cast_neg] at h₁
      linarith
    · intro h
      have hf : 0 < f (cancelCoord c x y) := by
        rw [cancelCoord, map_add, map_zsmul, map_zsmul]
        rcases h with h | h
        · exact add_pos_of_pos_of_nonneg (zsmul_pos h (neg_pos.mpr cy)) (zsmul_nonneg (hs y hy) cx.le)
        · exact add_pos_of_nonneg_of_pos (zsmul_nonneg (hs x hx) (neg_pos.mpr cy).le) (zsmul_pos h cx)
      specialize h₂ hf
      simp only [cancelCoord, map_add, map_zsmul, zsmul_eq_mul, Int.cast_neg] at h₂
      linarith
  obtain ⟨t,ht,ht'⟩ := betweenBounds A B r (fun x => 0 < f x) hb
  let L : M →+ ℝ := { toFun := fun x => l x + t * c x,
                       map_zero' := by simp,
                       map_add' := by intros; simp [mul_add, add_add_add_comm] }
  refine ⟨L, ?_⟩
  intro x hx
  change 0 ≤ l x + t * (c x : ℝ) ∧ (0 < f x → 0 < l x + t * (c x : ℝ))
  rcases lt_trichotomy (c x) 0 with h|h|h
  · have H : (c x : ℝ) < 0 := by exact_mod_cast h
    obtain ⟨h₁,h₂⟩ := ht' x (Finset.mem_filter.mpr ⟨hx,h⟩)
    have := (le_div_iff_of_neg H).mp h₁
    constructor
    · linarith
    · intro h; have := (lt_div_iff_of_neg H).mp (h₂ h); linarith
  · simpa [h] using hz x hx h
  · have H : (0:ℝ) < c x := by exact_mod_cast h
    obtain ⟨h₁,h₂⟩ := ht x (Finset.mem_filter.mpr ⟨hx,h⟩)
    have := (div_le_iff₀ H).mp h₁
    constructor
    · linarith
    · intro h; have := (div_lt_iff₀ H).mp (h₂ h); linarith

private lemma eliminate {ι : Type*} (b : Module.Basis ι ℤ M) (f : M →+ G)
    (I : Finset ι) (s : Finset M) (hs : ∀ x ∈ s, 0 ≤ f x)
    (supp : ∀ x ∈ s, ∀ j ∉ I, b.coord j x = 0) :
    ∃ l : M →+ ℝ, Good f s l := by
  classical
  induction I using Finset.induction_on generalizing s with
  | empty =>
    refine ⟨0, ?_⟩
    intro x hx
    have he : x = 0 := by
      apply b.repr.injective
      ext j
      rw [map_zero]
      exact supp x hx j (by simp)
    simp [he]
  | @insert i I hi ih =>
    let c := (b.coord i).toAddMonoidHom
    let A := s.filter fun x => 0 < c x
    let B := s.filter fun x => c x < 0
    let T := (s.filter fun x => c x = 0) ∪
      (A ×ˢ B).image fun p => cancelCoord c p.1 p.2
    have ht : ∀ z ∈ T, 0 ≤ f z ∧ ∀ j ∉ I, b.coord j z = 0 := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨hx,hc⟩ := Finset.mem_filter.mp hz
        refine ⟨hs z hx, fun j hj => ?_⟩
        by_cases e : j = i
        · subst j; exact hc
        · exact supp z hx j (by simp [e,hj])
      · obtain ⟨⟨x,y⟩,hp,rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
        obtain ⟨hx,cx⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy,cy⟩ := Finset.mem_filter.mp hy
        change 0 ≤ f (cancelCoord c x y) ∧ ∀ j ∉ I, b.coord j (cancelCoord c x y) = 0
        constructor
        · rw [cancelCoord, map_add, map_zsmul, map_zsmul]
          exact add_nonneg (zsmul_nonneg (hs x hx) (neg_pos.mpr cy).le)
            (zsmul_nonneg (hs y hy) cx.le)
        intro j hj
        rw [cancelCoord, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
        by_cases e : j = i
        · subst j
          change -c y * c x + c x * c y = 0
          simp [mul_comm]
        · have hj' : j ∉ insert i I := by simp [e,hj]
          rw [supp x hx j hj', supp y hy j hj']
          simp
    obtain ⟨l,hl⟩ := ih T (fun z hz => (ht z hz).1) (fun z hz => (ht z hz).2)
    refine restore f s c l ?_ ?_ hs
    · intro x hx hc
      exact hl x (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hc⟩))
    · intro x hx cx y hy cy
      apply hl
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,y),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx,cx⟩,
          Finset.mem_filter.mpr ⟨hy,cy⟩⟩, rfl⟩)

theorem finiteSigns : SignSpec.finiteSigns.{u,v} := by
  classical
  intro M _ hM G _ _ _ f s
  let := hM.1
  let := hM.2
  let b := Module.Free.chooseBasis ℤ M
  let T := (s ∪ s.image Neg.neg).filter fun x => 0 ≤ f x
  obtain ⟨l,hl⟩ := eliminate b f Finset.univ T (fun _ hx => (Finset.mem_filter.mp hx).2)
    (by simp)
  refine ⟨l.toIntLinearMap.liftBaseChange ℝ, ?_⟩
  intro m hm
  have eq : l.toIntLinearMap.liftBaseChange ℝ (toReal M m) = l m := by
    exact (LinearMap.liftBaseChange_tmul ℝ l.toIntLinearMap 1 m).trans (one_smul ℝ (l m))
  rw [eq]
  have hp (h : 0 ≤ f m) := hl m (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hm,h⟩)
  have hn (h : f m ≤ 0) : l m ≤ 0 ∧ (f m < 0 → l m < 0) := by
    have H := hl (-m) (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨m,hm,rfl⟩), by simpa using h⟩)
    simpa using H
  rcases lt_trichotomy (f m) 0 with h|h|h
  · have H := (hn h.le).2 h
    simp [h, H, h.ne, H.ne, not_lt_of_ge h.le, not_lt_of_ge H.le]
  · have H := le_antisymm (hn h.le).1 (hp h.ge).1
    simp [h,H]
  · have H := (hp h.le).2 h
    simp [h, H, h.ne', H.ne', not_lt_of_ge h.le, not_lt_of_ge H.le]

/-- A single functional tests integrality simultaneously on any finite
collection of characters, for example the union of several generating sets. -/
theorem integralCharacters (hM : IsLattice M) {k K : Type*} [Field k] [Field K]
    [Algebra k K] (V : ValuationSubring K) (p : Laurent k M →ₐ[k] K) (s : Finset M) :
    ∃ l : RealDual M, ∀ m ∈ s, 0 ≤ l (toReal M m) ↔ V.valuation (p (chi k m)) ≤ 1 := by
  let a (m : M) : V.ValueGroupˣ :=
    ((chi_isUnit k m).map p |>.map V.valuation).unit
  let g : M →+ Additive V.ValueGroupˣ :=
    { toFun := fun m => Additive.ofMul (a m)
      map_zero' := by
        change a 0 = 1
        apply Units.ext
        change V.valuation (p (chi k 0)) = 1
        simp
      map_add' := by
        intro m n
        change a (m+n) = a m * a n
        apply Units.ext
        change V.valuation (p (chi k (m+n))) = V.valuation (p (chi k m)) * V.valuation (p (chi k n))
        rw [chi_add, map_mul, map_mul] }
  obtain ⟨l,hl⟩ := finiteSigns hM (-g) s
  refine ⟨l, fun m hm => ?_⟩
  rw [← not_lt, (hl m hm).2.2, not_lt, AddMonoidHom.neg_apply, neg_nonneg]
  rfl

end GeoVolumeTwo.SignTest
