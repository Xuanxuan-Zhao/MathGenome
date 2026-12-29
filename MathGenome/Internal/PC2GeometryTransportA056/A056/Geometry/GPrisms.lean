import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPrisms
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GCylinders
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GDissection
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_01
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Module.Normalize

noncomputable section
open Set
open scoped RealInnerProductSpace Pointwise
namespace A056.Geometry.GPrisms
open private cut from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GDissection
variable {n : ℕ} {φ : Set (E n) → ℝ} {K : Set (E n)} {e : E n} {s t : ℝ}

def sweep (K : Set (E n)) (e : E n) (t : ℝ) :=
  K + (fun r : ℝ => r • e) '' Icc 0 t

theorem sweep_eq (ht : 0 ≤ t) : sweep K e t = K + segment ℝ 0 (t • e) := by
  have h := image_segment ℝ (LinearMap.toSpanSingleton ℝ _ e).toAffineMap 0 t
  rw [segment_eq_Icc ht] at h
  unfold sweep
  congr 1
  simpa using h

theorem mem_sweep {x : E n} :
    x ∈ sweep K e t ↔ ∃ r : ℝ, 0 ≤ r ∧ r ≤ t ∧ x - r • e ∈ K := by
  constructor
  · rintro ⟨y,hy,_,⟨r,hr,rfl⟩,rfl⟩
    exact ⟨r,hr.1,hr.2,by simpa⟩
  · rintro ⟨r,hr,ht,h⟩
    exact ⟨_,h,_,⟨r,⟨hr,ht⟩,rfl⟩,sub_add_cancel _ _⟩

theorem shifted {x : E n} (a : E n) (S : Set (E n)) :
    x ∈ (fun y => a + y) '' S ↔ x - a ∈ S := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa [add_comm] using hy
  · exact fun h => ⟨_,h,add_sub_cancel _ _⟩

theorem fiber (hc : Convex ℝ K) (x e : E n) :
    Convex ℝ {r : ℝ | x - r • e ∈ K} := by
  have h := hc.affine_preimage (AffineMap.lineMap (k := ℝ) x (x - e))
  simpa [preimage, AffineMap.lineMap_apply_module', sub_eq_add_neg, add_comm] using h

theorem compact_sweep (hk : IsCompact K) (e : E n) (t : ℝ) : IsCompact (sweep K e t) :=
  hk.add (isCompact_Icc.image (continuous_id.smul continuous_const))

theorem convex_sweep (hc : Convex ℝ K) (e : E n) (ht : 0 ≤ t) :
    Convex ℝ (sweep K e t) := by
  rw [sweep_eq ht]
  exact hc.add (convex_segment _ _)


theorem sweep_add (hv : IsContinuousInvariantValuation φ)
    (hk : IsCompact K) (hc : Convex ℝ K) (e : E n) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    φ (sweep K e (s+t)) + φ K = φ (sweep K e s) + φ (sweep K e t) := by
  let R := (fun y => s • e + y) '' sweep K e t
  have mr (x : E n) : x ∈ R ↔ ∃ r : ℝ, s ≤ r ∧ r ≤ s+t ∧ x - r • e ∈ K := by
    unfold R
    rw [shifted, mem_sweep]
    constructor
    · rintro ⟨r,h0,h1,hx⟩
      exact ⟨s+r,by linarith,by linarith,by rw [add_smul, ← sub_sub]; exact hx⟩
    · rintro ⟨r,h0,h1,hx⟩
      exact ⟨r-s,by linarith,by linarith,by rw [sub_sub, ← add_smul, add_sub_cancel]; exact hx⟩
  have hu : sweep K e s ∪ R = sweep K e (s+t) := by
    ext x
    rw [mem_union, mem_sweep, mr, mem_sweep]
    constructor
    · rintro (⟨r,a,b,c⟩|⟨r,a,b,c⟩) <;> exact ⟨r,by linarith,by linarith,c⟩
    · rintro ⟨r,a,b,c⟩
      rcases le_total r s with h|h
      · exact .inl ⟨r,a,h,c⟩
      · exact .inr ⟨r,h,b,c⟩
  have hi : sweep K e s ∩ R = (fun y => s • e + y) '' K := by
    ext x
    rw [mem_inter_iff, mem_sweep, mr, shifted]
    constructor
    · rintro ⟨⟨r,_,a,b⟩,⟨u,c,_,d⟩⟩
      have h := (fiber hc x e).segment_subset (x := r) (y := u) b d
      rw [segment_eq_Icc (a.trans c)] at h
      exact h (show s ∈ Icc r u from ⟨a,c⟩)
    · intro h
      exact ⟨⟨s,hs,le_rfl,h⟩,s,le_rfl,by linarith,h⟩
  have kt := compact_sweep hk e t
  have ct := convex_sweep hc e ht
  have h := hv.1.2 (sweep K e s) R (compact_sweep hk e s) (convex_sweep hc e hs)
    (kt.image (continuous_const.add continuous_id)) (ct.translate _)
    (hu.symm ▸ convex_sweep hc e (add_nonneg hs ht))
  rw [hu, hi, hv.2.2.1 K hk hc, show φ R = _ from hv.2.2.1 _ kt ct (s • e)] at h
  exact h

theorem height (he : ‖e‖ = 1) (x : E n) (r : ℝ) :
    ⟪e, x - r • e⟫ = ⟪e, x⟫ - r := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

theorem sweep_stable (hv : IsContinuousInvariantValuation φ) (hφ : IsSimpleValuation φ)
    (hk : IsCompact K) (hc : Convex ℝ K) (he : ‖e‖ = 1) (hs : 0 ≤ s) (ht : 0 ≤ t) {b : ℝ}
    (hb : ∀ x ∈ K, b - s ≤ ⟪e, x⟫ ∧ ⟪e, x⟫ ≤ b)
    (hz : ∀ A : Set (E n), IsCompact A → Convex ℝ A →
      (∀ x ∈ A, ⟪e,x⟫ = b) → φ (A + segment ℝ 0 (t • e)) = 0) :
    φ (sweep K e (s+t)) = φ (sweep K e s) := by
  let A := sweep K e s ∩ {y | ⟪e,y⟫ = b}
  let U := sweep K e s ∩ {y | b ≤ ⟪e,y⟫}
  let R := sweep K e (s+t) ∩ {y | b ≤ ⟪e,y⟫}
  have bound (x : E n) (r : ℝ) (h : x - r • e ∈ K) :
      b - s ≤ ⟪e,x⟫ - r ∧ ⟪e,x⟫ - r ≤ b := by
    simpa only [height he] using hb _ h
  have lo : sweep K e (s+t) ∩ {y | ⟪e,y⟫ ≤ b} =
      sweep K e s ∩ {y | ⟪e,y⟫ ≤ b} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_sweep]
    constructor
    · rintro ⟨⟨r,a,c,d⟩,l⟩
      exact ⟨⟨r,a,by linarith [bound x r d],d⟩,l⟩
    · rintro ⟨⟨r,a,c,d⟩,l⟩
      exact ⟨⟨r,a,by linarith,d⟩,l⟩
  have up : R ∩ {y | b+t ≤ ⟪e,y⟫} = (fun y => t • e + y) '' U := by
    ext x
    unfold R U
    rw [shifted]
    simp only [mem_inter_iff, mem_ofPred_eq, mem_sweep, height he]
    constructor
    · rintro ⟨⟨⟨r,a,c,d⟩,l⟩,u⟩
      exact ⟨⟨r-t,by linarith [bound x r d],by linarith,
        by rw [sub_sub, ← add_smul, add_sub_cancel]; exact d⟩,by linarith⟩
    · rintro ⟨⟨r,a,c,d⟩,l⟩
      exact ⟨⟨⟨t+r,by linarith,by linarith,by rw [add_smul, ← sub_sub]; exact d⟩,
        by linarith⟩,by linarith⟩
  have mid : R ∩ {y | ⟪e,y⟫ ≤ b+t} = sweep A e t := by
    ext x
    unfold R A
    simp only [mem_inter_iff, mem_ofPred_eq, mem_sweep, height he]
    constructor
    · rintro ⟨⟨⟨r,a,c,d⟩,l⟩,u⟩
      have h := bound x r d
      refine ⟨⟪e,x⟫ - b,by linarith,by linarith,⟨r - (⟪e,x⟫ - b),by linarith,by linarith,?_⟩,by ring⟩
      rw [sub_sub, ← add_smul, add_sub_cancel]
      exact d
    · rintro ⟨r,a,c,⟨u,f,g,h⟩,l⟩
      exact ⟨⟨⟨r+u,by linarith,by linarith,by rw [add_smul, ← sub_sub]; exact h⟩,
        by linarith⟩,by linarith⟩
  have ks := compact_sweep hk e s
  have cs := convex_sweep hc e hs
  have kl := compact_sweep hk e (s+t)
  have cl := convex_sweep hc e (add_nonneg hs ht)
  have closed : IsClosed {y | b ≤ ⟪e,y⟫} :=
    isClosed_le continuous_const (continuous_const.inner continuous_id)
  have cv : Convex ℝ {y | b ≤ ⟪e,y⟫} := convex_halfSpace_ge (innerSL ℝ e).toLinearMap.isLinear b
  have zero : φ (sweep A e t) = 0 := by
    rw [sweep_eq ht]
    exact hz A (ks.inter_right (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
      (cs.inter (convex_hyperplane (innerSL ℝ e).toLinearMap.isLinear b)) (fun _ h => h.2)
  have ne : e ≠ 0 := by intro h; simp [h] at he
  have splitR := cut hφ (kl.inter_right closed) (cl.inter cv) ne (b+t)
  rw [mid, up, zero, zero_add, hv.2.2.1 U (ks.inter_right closed) (cs.inter cv)] at splitR
  rw [cut hφ kl cl ne b, lo, splitR]
  exact (cut hφ ks cs ne b).symm

open GCylinders
variable {m : ℕ} {ψ : Set (E (m+1)) → ℝ}

theorem segment_invariant (hv : IsContinuousInvariantValuation ψ)
    (hφ : IsSimpleValuation ψ) (hz : GCylinders.conclusion ψ)
    (Q : Set (E (m+1))) (hk : IsCompact Q) (hc : Convex ℝ Q) (v : E (m+1)) :
    ψ (Q + segment ℝ 0 v) = ψ Q := by
  by_cases h : v = 0
  · rw [h, segment_same, Set.singleton_zero, add_zero]
  let u := NormedSpace.normalize v
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize h
  obtain ⟨B,hB⟩ := hk.bddAbove_image (f := fun x => |⟪u,x⟫|)
    (continuous_const.inner continuous_id).abs.continuousOn
  let b := max B 0
  have hb : 0 ≤ b := le_max_right _ _
  have hbound : ∀ x ∈ Q, b - (b+b) ≤ ⟪u,x⟫ ∧ ⟪u,x⟫ ≤ b := by
    intro x hx
    have hh : |⟪u,x⟫| ≤ b := (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    simpa only [sub_add_cancel_left] using abs_le.mp hh
  have ha := sweep_add hv hk hc u (add_nonneg hb hb) (norm_nonneg v)
  rw [sweep_stable hv hφ hk hc hu (add_nonneg hb hb) (norm_nonneg v) hbound
    (hz.2.2 u hu b _ (norm_nonneg v)), sweep_eq (norm_nonneg v), show ‖v‖ • u = v from
      NormedSpace.norm_smul_normalize v] at ha
  exact (add_left_cancel ha).symm

theorem add_segment (hv : IsContinuousInvariantValuation φ)
    (h : ∀ Q, IsCompact Q → Convex ℝ Q → ∀ v, φ (Q + segment ℝ 0 v) = φ Q)
    (hk : IsCompact K) (hc : Convex ℝ K) (a b : E n) :
    φ (K + segment ℝ a b) = φ K := by
  have eq : K + segment ℝ a b = (fun x => a + x) '' K + segment ℝ 0 (b-a) := by
    have tr := segment_translate_image ℝ a 0 (b-a)
    rw [add_zero, add_sub_cancel] at tr
    rw [← tr]
    apply Subset.antisymm
    · rintro _ ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,_,hy,(add_assoc a x y).trans (add_left_comm a x y)⟩
    · rintro _ ⟨_,⟨x,hx,rfl⟩,y,hy,rfl⟩
      exact ⟨_,hx,_,⟨y,hy,rfl⟩,((add_assoc a x y).trans (add_left_comm a x y)).symm⟩
  rw [eq, h ((fun x => a + x) '' K) (hk.image (continuous_const.add continuous_id)) (hc.translate a), hv.2.2.1 K hk hc]

theorem add_zonoid (hv : IsContinuousInvariantValuation φ)
    (h : ∀ Q, IsCompact Q → Convex ℝ Q → ∀ v, φ (Q + segment ℝ 0 v) = φ Q)
    (hk : IsCompact K) (hc : Convex ℝ K) (Z : ConvexBody (E n)) (hZ : IsZonoid Z) :
    φ (K + (Z : Set (E n))) = φ K := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · simp
  let Q : ConvexBody (E n) := ⟨K,hc,hk,hne⟩
  have cont : Continuous (fun Y : ConvexBody (E n) => φ (↑(Q + Y) : Set (E n))) :=
    hv.2.1.comp (continuous_body_add.comp (continuous_const.prodMk continuous_id))
  suffices closure {Y : ConvexBody (E n) | IsZonotope Y} ⊆
      {Y | φ (↑(Q + Y) : Set (E n)) = φ K} from this hZ
  apply closure_minimal _ (isClosed_eq cont continuous_const)
  rintro Y ⟨k,a,b,eq⟩
  change φ (K + (Y : Set (E n))) = φ K
  rw [eq]
  suffices ∀ S : Finset (Fin k), ∀ L : Set (E n), IsCompact L → Convex ℝ L →
      φ (L + ∑ i ∈ S, segment ℝ (a i) (b i)) = φ L from this _ K hk hc
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    intro L hl cl
    have ks : IsCompact (segment ℝ (a i) (b i)) := by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    rw [Finset.sum_insert hi, ← add_assoc, ih _ (hl.add ks) (cl.add (convex_segment _ _)),
      add_segment hv h hl cl]

theorem invariance (hm : 1 ≤ m) (ih : classification m) (ψ : Set (E (m+1)) → ℝ)
    (hv : IsContinuousInvariantValuation ψ) (hs : IsSimpleValuation ψ)
    (he : IsEvenValuation ψ) (hz : ψ (cube (m+1)) = 0) : GPrisms.conclusion ψ := by
  have cyl := GCylinders.vanish hm ih ψ hv hs he hz
  have seg := segment_invariant hv hs cyl
  refine ⟨?_,seg,fun _ hk hc => add_zonoid hv seg hk hc,?_⟩
  · intro P hk hc e hu b hp v
    rw [seg P hk hc]
    have h := cyl.2.2 e hu b 0 le_rfl P hk hc hp
    rw [zero_smul, segment_same, Set.singleton_zero, add_zero] at h
    exact h
  · intro Z hZ
    have h := add_zonoid hv seg (K := {(0 : E (m+1))}) isCompact_singleton
      (convex_singleton _) Z hZ
    obtain ⟨v,hv0⟩ := exists_ne (0 : E (m+1))
    have z := cyl.2.2 _ (NormedSpace.norm_normalize hv0) 0 0 le_rfl
      {(0 : E (m+1))} isCompact_singleton (convex_singleton _) (by simp)
    rw [zero_smul, segment_same, Set.singleton_zero, add_zero] at z
    rw [Set.singleton_zero, z, zero_add] at h
    exact h

end A056.Geometry.GPrisms
