import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSupportDensity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_01
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem support_join_exists (K L : ConvexBody V) :
    ∃ M : ConvexBody V, ∀ u, bodySupport M u = max (bodySupport K u) (bodySupport L u) := by
  let S := (K : Set V) ∪ (L : Set V)
  have hs : S ⊆ closure (convexHull ℝ S) :=
    (subset_convexHull ℝ S).trans subset_closure
  let M : ConvexBody V := ⟨closure (convexHull ℝ S), (convex_convexHull ℝ S).closure,
    (isBounded_convexHull.mpr (K.isBounded.union L.isBounded)).isCompact_closure,
    K.nonempty.mono (Set.subset_union_left.trans hs)⟩
  refine ⟨M, fun u => le_antisymm ?_ (max_le
    ((le_iff_support K M).mp (Set.subset_union_left.trans hs) u)
    ((le_iff_support L M).mp (Set.subset_union_right.trans hs) u))⟩
  let r := max (bodySupport K u) (bodySupport L u)
  have h : S ⊆ {x : V | ⟪x,u⟫ ≤ r} := by
    rintro x (hx | hx)
    · exact le_max_of_le_left (inner_le_bodySupport (K := K) hx u)
    · exact le_max_of_le_right (inner_le_bodySupport (K := L) hx u)
  have hc : Convex ℝ {x : V | ⟪x,u⟫ ≤ r} :=
    convex_halfSpace_le (f := fun x : V => ⟪x,u⟫)
      ⟨fun x y => inner_add_left _ _ _, fun a x => real_inner_smul_left _ _ _⟩ r
  have hm : (M : Set V) ⊆ {x : V | ⟪x,u⟫ ≤ r} :=
    closure_minimal (convexHull_min h hc)
      (isClosed_le (continuous_id.inner continuous_const) continuous_const)
  obtain ⟨x,hx,he⟩ := (support_max M u).1
  rw [← he]
  exact hm hx

local notation "Sph" => Metric.sphere (0 : V) 1

private def differences (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Set C(Metric.sphere (0 : V) 1, ℝ) :=
  {f | ∃ K L : ConvexBody V, ∀ x, f x = bodySupport K x.val - bodySupport L x.val}

omit [FiniteDimensional ℝ V] in
private theorem neg_diff_mem {f : C(Sph, ℝ)} (hf : f ∈ differences V) :
    -f ∈ differences V := by
  obtain ⟨K,L,h⟩ := hf
  exact ⟨L,K,fun x => by rw [ContinuousMap.neg_apply, h, neg_sub]⟩

private theorem sup_diff_mem (f : C(Sph, ℝ)) (hf : f ∈ differences V)
    (g : C(Sph, ℝ)) (hg : g ∈ differences V) : f ⊔ g ∈ differences V := by
  obtain ⟨K,L,h⟩ := hf
  obtain ⟨P,Q,k⟩ := hg
  obtain ⟨M,hm⟩ := support_join_exists (K + Q) (P + L)
  refine ⟨M,L + Q,fun x => ?_⟩
  change max (f x) (g x) = _
  rw [h, k, hm, support_add, support_add, support_add, ← max_sub_sub_right]
  congr 1 <;> ring

private def restrictedSupport (K : ConvexBody V) : C(Sph, ℝ) :=
  ⟨fun x => bodySupport K x.val, (continuous_bodySupport K).comp continuous_subtype_val⟩

private theorem affine_diff (a : V) (b : ℝ) :
    ∃ f ∈ differences V, ∀ x : Sph, f x = ⟪a,x.val⟫ + b := by
  let A : ConvexBody V := ⟨{a}, convex_singleton a, isCompact_singleton, Set.singleton_nonempty a⟩
  let K := A + (|b| + b) • unitBody V
  let L := |b| • unitBody V
  refine ⟨restrictedSupport K - restrictedSupport L, ⟨K,L,fun _ => rfl⟩, fun x => ?_⟩
  have hx : ‖x.val‖ = 1 := by simpa using x.property
  have ha : bodySupport A x.val = ⟪a,x.val⟫ := by
    obtain ⟨z,hz,he⟩ := (support_max A x.val).1
    have : z = a := hz
    subst z
    exact he.symm
  change bodySupport K x.val - bodySupport L x.val = _
  unfold K L
  rw [support_add, ha, support_smul _ _ (by linarith [neg_le_abs b]),
    support_smul _ _ (abs_nonneg b), support_unitBody _ hx]
  ring

private theorem diff_sep : (differences V).SeparatesPointsStrongly := by
  intro v x y
  by_cases h : x = y
  · subst y
    obtain ⟨f,hf,e⟩ := affine_diff (0 : V) (v x)
    exact ⟨f,hf,by simp [e],by simp [e]⟩
  let d := x.val - y.val
  have hd : d ≠ 0 := sub_ne_zero.mpr (fun e => h (Subtype.ext e))
  have hn : ⟪d,d⟫ ≠ 0 := by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hd)
  let a := ((v x - v y) / ⟪d,d⟫) • d
  have he : ⟪a,x.val⟫ - ⟪a,y.val⟫ = v x - v y := by
    rw [← inner_sub_right, real_inner_smul_left]
    exact div_mul_cancel₀ _ hn
  obtain ⟨f,hf,e⟩ := affine_diff a (v y - ⟪a,y.val⟫)
  exact ⟨f,hf,by rw [e]; linarith,by rw [e]; ring⟩

theorem dense_support_span (_hn : 2 ≤ Module.finrank ℝ V) :
    Dense (↑(Submodule.span ℝ
      {f : C(Sph, ℝ) | ∃ K : ConvexBody V,
        ∀ x, f x = bodySupport K x.val}) : Set C(Sph, ℝ)) := by
  have hi : ∀ f ∈ differences V, ∀ g ∈ differences V, f ⊓ g ∈ differences V := by
    intro f hf g hg
    have h := neg_diff_mem (sup_diff_mem _ (neg_diff_mem hf) _ (neg_diff_mem hg))
    simpa only [neg_sup, neg_neg] using h
  have hne : (differences V).Nonempty := by
    obtain ⟨f,hf,_⟩ := affine_diff (0 : V) 0
    exact ⟨f,hf⟩
  have hd : Dense (differences V) := by
    rw [dense_iff_closure_eq]
    exact ContinuousMap.sublattice_closure_eq_top _ hne hi sup_diff_mem diff_sep
  apply hd.mono
  rintro f ⟨K,L,h⟩
  have e : f = restrictedSupport K - restrictedSupport L := ContinuousMap.ext h
  rw [e]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨K,fun _ => rfl⟩)
    (Submodule.subset_span ⟨L,fun _ => rfl⟩)

end A056.Geometry
