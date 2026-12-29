import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GDissection
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyRows
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open scoped RealInnerProductSpace
open Filter Topology
namespace A056.Geometry.GDissection
variable {n : ℕ} {φ : Set (E n) → ℝ} {K : Set (E n)}

private theorem vanishes (hv : IsSimpleValuation φ) (hk : IsCompact K)
    (hc : Convex ℝ K) (he : ¬ (interior K).Nonempty) : φ K = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact hv.1.1
  apply hv.2 K hk hc
  have hne : (affineSpan ℝ K).direction ≠ ⊤ := fun h =>
    he (hc.interior_nonempty_iff_affineSpan_eq_top.mpr
      ((AffineSubspace.direction_eq_top_iff_of_nonempty
        (hn.mono (subset_affineSpan ℝ K))).mp h))
  simpa [affineDim, E] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)

private theorem normal_zero {a x : E n} {b : ℝ} (hx : x ∈ interior K)
    (h : ∀ y ∈ K, b ≤ ⟪a, y⟫) (hl : ⟪a, x⟫ ≤ b) : a = 0 := by
  have hm : IsLocalMin (innerSL ℝ a) x :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) fun y hy => hl.trans (h y hy)
  have hz := hm.hasFDerivAt_eq_zero (innerSL ℝ a).hasFDerivAt
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (DFunLike.congr_fun hz a)

private theorem cut (hv : IsSimpleValuation φ) (hk : IsCompact K)
    (hc : Convex ℝ K) {a : E n} (ha : a ≠ 0) (b : ℝ) :
    φ K = φ (K ∩ {x | ⟪a, x⟫ ≤ b}) + φ (K ∩ {x | b ≤ ⟪a, x⟫}) := by
  let L := K ∩ {x | ⟪a, x⟫ ≤ b}
  let R := K ∩ {x | b ≤ ⟪a, x⟫}
  have kl : IsCompact L := hk.inter_right (isClosed_le (continuous_const.inner continuous_id) continuous_const)
  have kr : IsCompact R := hk.inter_right (isClosed_le continuous_const (continuous_const.inner continuous_id))
  have cl : Convex ℝ L := hc.inter (convex_halfSpace_le (innerSL ℝ a).toLinearMap.isLinear b)
  have cr : Convex ℝ R := hc.inter (convex_halfSpace_ge (innerSL ℝ a).toLinearMap.isLinear b)
  have hu : L ∪ R = K := by
    ext x
    simp only [L, R, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, ← and_or_left,
      le_total, and_true]
  have he : φ (L ∩ R) = 0 := by
    apply vanishes hv (kl.inter kr) (cl.inter cr)
    rintro ⟨x, hx⟩
    exact ha (normal_zero hx (b := b) (fun _ hy => hy.2.2) (interior_subset hx).1.2)
  have hv' := hv.1.2 L R kl cl kr cr (hu.symm ▸ hc)
  rw [hu, he, add_zero] at hv'
  exact hv'

variable {ι : Type} [Fintype ι] {Q : ι → Set (E n)}

private def Respects (J : Set (E n)) (r : E n × ℝ) : Prop :=
  ∀ x ∈ interior J, ⟪r.1, x⟫ ≤ r.2 → ∀ y ∈ J, ⟪r.1, y⟫ ≤ r.2

private theorem compact_poly {P : Set (E n)} (hp : IsPolytope P) : IsCompact P :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨hp.1.isClosed, hp.2⟩

/-- It suffices to verify the identity on cells respecting all rows. -/
private theorem refine_rows (hv : IsSimpleValuation φ) (hq : ∀ i, IsPolytope (Q i))
    {H : Set (E n × ℝ)} (hf : H.Finite) (hk : IsCompact K) (hc : Convex ℝ K)
    (base : ∀ J ⊆ K, IsCompact J → Convex ℝ J → (∀ r ∈ H, Respects J r) →
      φ J = ∑ i, φ (J ∩ Q i)) :
    φ K = ∑ i, φ (K ∩ Q i) := by
  induction H, hf using Set.Finite.induction_on generalizing K with
  | empty => exact base K Set.Subset.rfl hk hc (by simp)
  | @insert r H _ _ ih =>
    rcases r with ⟨a,b⟩
    have step : ∀ S : Set (E n), IsClosed S → Convex ℝ S →
        (∀ J ⊆ S, Respects J (a,b)) →
        φ (K ∩ S) = ∑ i, φ (K ∩ S ∩ Q i) := by
      intro S hs cs hr
      apply ih (hk.inter_right hs) (hc.inter cs)
      intro J hj kj cj hJ
      apply base J (hj.trans Set.inter_subset_left) kj cj
      intro r hr'
      rcases Set.mem_insert_iff.mp hr' with rfl | h
      · exact hr J (hj.trans Set.inter_subset_right)
      · exact hJ r h
    by_cases ha : a = 0
    · subst a
      simpa using step Set.univ isClosed_univ convex_univ
        (by simp [Respects] <;> intros <;> assumption)
    let L := {x | ⟪a, x⟫ ≤ b}
    let R := {x | b ≤ ⟪a, x⟫}
    have left := step L (isClosed_le (continuous_const.inner continuous_id) continuous_const)
      (convex_halfSpace_le (innerSL ℝ a).toLinearMap.isLinear b)
      (fun _ hj _ _ _ _ hy => hj hy)
    have right := step R (isClosed_le continuous_const (continuous_const.inner continuous_id))
      (convex_halfSpace_ge (innerSL ℝ a).toLinearMap.isLinear b)
      (fun _ hj _ hx hx' => (ha (normal_zero hx (b := b) (fun _ hy => hj hy) hx')).elim)
    rw [cut hv hk hc ha b, left, right, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Set.inter_right_comm K L, Set.inter_right_comm K R]
    exact (cut hv (hk.inter (compact_poly (hq i))) (hc.inter (hq i).1.convex) ha b).symm

theorem additive {φ : Set (E n) → ℝ} (hv : IsSimpleValuation φ)
    {P : Set (E n)} (hp : IsPolytope P) {ι : Type} [Fintype ι] (Q : ι → Set (E n))
    (hq : ∀ i, IsPolytope (Q i)) (hu : (⋃ i, Q i) = P)
    (hd : Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j)))) :
    φ P = ∑ i, φ (Q i) := by
  classical
  choose I hI a b he using fun i => (hq i).1
  let rows := fun i => Set.range (fun j : I i => (a i j, b i j))
  have hf : (⋃ i, rows i).Finite := Set.finite_iUnion fun i => Set.finite_range _
  have sub (i : ι) : Q i ⊆ P := hu ▸ Set.subset_iUnion Q i
  suffices φ P = ∑ i, φ (P ∩ Q i) by
    simpa only [fun i => Set.inter_eq_self_of_subset_right (sub i)] using this
  apply refine_rows hv hq hf (compact_poly hp) hp.1.convex
  intro J hj kj cj hr
  have zero (i : ι) (hi : ¬ (interior (J ∩ Q i)).Nonempty) : φ (J ∩ Q i) = 0 :=
    vanishes hv (kj.inter (compact_poly (hq i))) (cj.inter (hq i).1.convex) hi
  by_cases hn : (interior J).Nonempty
  · obtain ⟨x, hx⟩ := hn
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hu.symm ▸ hj (interior_subset hx) : x ∈ ⋃ i, Q i)
    have hsub : J ⊆ Q i := by
      rw [he i] at hi ⊢
      intro y hy j
      exact hr (a i j, b i j) (Set.mem_iUnion.mpr ⟨i, j, rfl⟩) x hx (hi j) y hy
    rw [Finset.sum_eq_single i, Set.inter_eq_self_of_subset_left hsub]
    · intro j _ hji
      apply zero
      rintro ⟨y, hy⟩
      exact Set.disjoint_left.mp (hd hji)
        (interior_mono Set.inter_subset_right hy)
        (interior_mono (Set.inter_subset_left.trans hsub) hy)
    · simp
  · rw [vanishes hv kj cj hn]
    exact (Finset.sum_eq_zero fun i _ => zero i
      (fun h => hn (h.mono (interior_mono Set.inter_subset_left)))).symm

end A056.Geometry.GDissection
