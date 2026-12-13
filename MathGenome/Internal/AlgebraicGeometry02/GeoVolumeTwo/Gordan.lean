import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ConeDual
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Gordan
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace GeoVolumeTwo.Gordan
open Toric
universe u
variable {N : Type u} [AddCommGroup N] {σ τ : Set (RealSpace N)}

theorem zeroCone : GordanSpec.zeroCone.{u} := by
  intro N _
  exact chartMonoid_zero

theorem saturated : GordanSpec.saturated.{u} := by
  intro N _ σ m n hn h x hx
  have hp : 0 ≤ extendCharacter N (n • m) x := h x hx
  rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at hp
  exact nonneg_of_mul_nonneg_right hp (by exact_mod_cast hn : (0 : ℝ) < n)

private lemma boxBound {r : ℕ} (w : Fin r → Character N) (m : Character N)
    (a : Fin r → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (he : extendCharacter N m = ∑ i, a i • extendCharacter N (w i)) (v : N) :
    |m v| ≤ ∑ i, |w i v| := by
  have ev (f : Character N) : extendCharacter N f (toReal N v) = (f v : ℝ) :=
    pairing_lattice f v
  have h : |(m v : ℝ)| ≤ ∑ i, |(w i v : ℝ)| := by
    rw [← ev m, he, LinearMap.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [LinearMap.smul_apply, smul_eq_mul, ev, abs_mul, abs_of_nonneg (ha i).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (ha i).2
  exact_mod_cast h

lemma finiteBox (hl : IsLattice N) {r : ℕ} (w : Fin r → Character N) :
    {m : Character N | ∃ a : Fin r → ℝ, (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧
      extendCharacter N m = ∑ i, a i • extendCharacter N (w i)}.Finite := by
  classical
  obtain ⟨hf,hr⟩ := hl
  let b := Module.Free.chooseBasis ℤ N
  let B := fun j => ∑ i, |w i (b j)|
  apply Set.Finite.of_finite_image (f := fun m : Character N => fun j => m (b j))
  · apply (Set.finite_Icc (-B) B).subset
    rintro _ ⟨m, ⟨a,ha,he⟩, rfl⟩
    exact ⟨fun j => (abs_le.mp (boxBound w m a ha he (b j))).1,
      fun j => (abs_le.mp (boxBound w m a ha he (b j))).2⟩
  · intro m _ n _ h
    exact b.ext fun j => congrFun h j

theorem finiteGeneration : GordanSpec.finiteGeneration.{u} := by
  intro N _ hl σ hs
  obtain ⟨r,w,hw⟩ := ConeDual.generators hl hs
  refine ⟨r,w,hw,finiteBox hl w,le_antisymm ?_ ?_⟩
  · apply AddSubmonoid.closure_le.mpr
    rintro m (⟨i,rfl⟩ | ⟨a,ha,he⟩)
    · change extendCharacter N (w i) ∈ dualCone σ
      rw [hw]
      exact ConeDual.combMem (fun j => extendCharacter N (w j)) i
    · change extendCharacter N m ∈ dualCone σ
      rw [hw]
      exact ⟨a,fun i => (ha i).1,he⟩
  · intro m hm
    change extendCharacter N m ∈ dualCone σ at hm
    rw [hw] at hm
    obtain ⟨a,ha,he⟩ := hm
    let p := ∑ i, ⌊a i⌋₊ • w i
    rw [← sub_add_cancel m p]
    apply AddSubmonoid.add_mem
    · apply AddSubmonoid.subset_closure
      refine Or.inr ⟨fun i => a i - ⌊a i⌋₊, fun i => ?_, ?_⟩
      · exact ⟨sub_nonneg.mpr (Nat.floor_le (ha i)), by linarith [Nat.lt_floor_add_one (a i)]⟩
      · dsimp [p]
        rw [map_sub, he, map_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_nsmul]
        apply LinearMap.ext
        intro x
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, sub_mul]
    · apply AddSubmonoid.sum_mem
      intro i _
      apply AddSubmonoid.nsmul_mem
      exact AddSubmonoid.subset_closure (Or.inl ⟨i,rfl⟩)

private lemma shiftScalar (a b : ℝ) (hb : 0 ≤ b) (ha : b = 0 → 0 ≤ a) :
    ∃ n : ℕ, ∀ k : ℕ, n ≤ k → 0 ≤ a + (k : ℝ) * b := by
  rcases hb.eq_or_lt with h | h
  · subst b
    exact ⟨0, fun k _ => by simpa using ha rfl⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (-a / b)
  refine ⟨n,fun k hk => ?_⟩
  have ht := (div_lt_iff₀ h).mp (hn.trans_le (Nat.cast_le.mpr hk))
  linarith

lemma shift (hs : RationalPolyhedral σ) {e : Character N} (he : e ∈ chartMonoid σ)
    (m : Character N) (hm : ∀ x ∈ σ, extendCharacter N e x = 0 → 0 ≤ extendCharacter N m x) :
    ∃ n : ℕ, m + n • e ∈ chartMonoid σ := by
  obtain ⟨r,w,rfl⟩ := hs
  let v := toReal N ∘ w
  have hv (i) : v i ∈ positiveSpan w := ConeDual.combMem v i
  choose n hn using fun i => shiftScalar (extendCharacter N m (v i))
    (extendCharacter N e (v i)) (he _ (hv i)) (hm _ (hv i))
  refine ⟨∑ i, n i, ?_⟩
  change extendCharacter N _ ∈ dualCone (ConeDual.Comb v)
  rw [ConeDual.dualComb]
  intro i
  rw [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul]
  exact hn i _ (Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i))

theorem differences : GordanSpec.differences.{u} := by
  intro N _ hl σ hs m
  obtain ⟨e,he,hpos⟩ := ConeDual.positiveModLines hl hs.1
  have hm : ∀ x ∈ σ, extendCharacter N e x = 0 → 0 ≤ extendCharacter N m x := by
    intro x hx hz
    rw [hs.2 x hx (hpos x hx hz), map_zero]
  obtain ⟨n,hn⟩ := shift hs.1 he m hm
  exact ⟨_,hn,_,(chartMonoid σ).nsmul_mem he n, (add_sub_cancel_right m _).symm⟩

theorem faceLocalization : GordanSpec.faceLocalization.{u} := by
  intro N _ hl σ τ hs ht
  obtain ⟨_,e,he,hz,hp⟩ := ConeDual.expose hl hs ht
  refine ⟨e,he,hz,hp,fun m => ⟨fun h => ?_, ?_⟩⟩
  · have hm : ∀ x ∈ σ, extendCharacter N e x = 0 → 0 ≤ extendCharacter N m x := by
      intro x hx hzero
      apply h x
      by_contra hout
      exact (hp x ⟨hx,hout⟩).ne' hzero
    obtain ⟨n,hn⟩ := shift hs he m hm
    exact ⟨_,hn,n,by rw [smul_neg, add_neg_cancel_right]⟩
  · rintro ⟨a,ha,n,rfl⟩ x hx
    change 0 ≤ extendCharacter N (a + n • -e) x
    rw [map_add, map_nsmul, map_neg, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, hz x hx, neg_zero, smul_zero, add_zero]
    exact ha x (ConeDual.faceSub ht hx)

end GeoVolumeTwo.Gordan
