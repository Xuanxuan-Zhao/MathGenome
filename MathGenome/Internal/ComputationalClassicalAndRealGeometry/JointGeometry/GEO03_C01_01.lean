import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Affine
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C01_01

/-! GEO03-C01-01. Affine frames and barycentric coordinates. -/

open scoped BigOperators

namespace JointGeometry.GEO03

variable {K V P W Q ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]

theorem weightedSumAt_origin_independent
    (O O' : P) (s : Finset ι) (w : ι → K) (p : ι → P)
    (hw : (∑ i ∈ s, w i) = 1) :
    weightedSumAt O s w p = weightedSumAt O' s w p :=
  (weightedSumAt_eq_affineCombination O s w p hw).trans
    (weightedSumAt_eq_affineCombination O' s w p hw).symm

theorem existsUnique_frameWeights {n : ℕ} (p : Fin (n + 1) → P)
    (hp : IsAffineFrame K p) (O x : P) :
    ∃! w : Fin (n + 1) → K, (∑ i, w i) = 1 ∧ weightedSumAt O Finset.univ w p = x := by
  obtain ⟨b, rfl⟩ := (isAffineFrame_iff_exists_affineBasis p).mp hp
  have hsum := b.sum_coord_apply_eq_one x
  refine ⟨fun i => b.coord i x, ⟨hsum, ?_⟩, ?_⟩
  · rw [weightedSumAt_eq_affineCombination _ _ _ _ hsum]
    exact b.affineCombination_coord_eq_self x
  · rintro w ⟨hw, hrepr⟩
    rw [weightedSumAt_eq_affineCombination _ _ _ _ hw] at hrepr
    funext i
    rw [← hrepr]
    exact (b.coord_apply_combination_of_mem (Finset.mem_univ i) hw).symm

variable [AddCommGroup W] [Module K W] [AddTorsor W Q]

private theorem affineMaps_eq_of_frame {n : ℕ} {p : Fin (n + 1) → P}
    (hp : IsAffineFrame K p) {f g : P →ᵃ[K] Q} (h : ∀ i, f (p i) = g (p i)) :
    f = g := by
  obtain ⟨basis, hbasis⟩ := hp
  apply AffineMap.ext_linear _ (h 0)
  apply basis.ext
  intro i
  rw [hbasis, f.linear_apply_vsub, g.linear_apply_vsub, h i.succ, h 0]

theorem existsUnique_affineMap_of_frame {n : ℕ} (p : Fin (n + 1) → P)
    (q : Fin (n + 1) → Q) (hp : IsAffineFrame K p) :
    ∃! f : P →ᵃ[K] Q, ∀ i, f (p i) = q i := by
  obtain ⟨basis, hbasis⟩ := hp
  let L : V →ₗ[K] W := basis.constr K (fun i => q i.succ -ᵥ q 0)
  let f : P →ᵃ[K] Q :=
    AffineMap.mk' (fun x => L (x -ᵥ p 0) +ᵥ q 0) L (p 0) (by simp)
  have hf : ∀ i, f (p i) = q i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change L (p 0 -ᵥ p 0) +ᵥ q 0 = q 0
      simp
    · change L (p j.succ -ᵥ p 0) +ᵥ q 0 = q j.succ
      rw [← hbasis j]
      simp [L]
  exact ⟨f, hf, fun g hg => affineMaps_eq_of_frame ⟨basis, hbasis⟩
    (fun i => (hg i).trans (hf i).symm)⟩

theorem affineMap_of_frames_isEquiv {n : ℕ} (p : Fin (n + 1) → P)
    (q : Fin (n + 1) → Q) (f : P →ᵃ[K] Q) (hp : IsAffineFrame K p)
    (hq : IsAffineFrame K q) (hf : ∀ i, f (p i) = q i) :
    ∃ e : P ≃ᵃ[K] Q, e.toAffineMap = f := by
  obtain ⟨g, hg, _⟩ := existsUnique_affineMap_of_frame q p hq
  have hgf : g.comp f = AffineMap.id K P :=
    affineMaps_eq_of_frame hp (by intro i; simp [hf, hg])
  have hfg : f.comp g = AffineMap.id K Q :=
    affineMaps_eq_of_frame hq (by intro i; simp [hf, hg])
  have leftInverse : Function.LeftInverse g f := fun x => AffineMap.congr_fun hgf x
  have rightInverse : Function.RightInverse g f := fun x => AffineMap.congr_fun hfg x
  exact ⟨AffineEquiv.ofBijective ⟨leftInverse.injective, rightInverse.surjective⟩, rfl⟩

theorem mem_lineThrough_iff_exists_weights (a b x : P) (h : a ≠ b) :
    x ∈ lineThrough K a b h ↔
    ∃ t : K, weightedSumAt a Finset.univ ![1 - t, t] ![a, b] = x := by
  have hweights (t : K) :
      weightedSumAt a Finset.univ ![1 - t, t] ![a, b] = AffineMap.lineMap a b t := by
    simp [weightedSumAt, Fin.sum_univ_two, AffineMap.lineMap_apply]
  simp_rw [hweights, lineThrough_eq_affineSpan]
  exact mem_affineSpan_pair_iff_exists_lineMap_eq

end JointGeometry.GEO03
