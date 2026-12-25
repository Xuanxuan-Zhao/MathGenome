import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FilteredPages
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.MultiplicativePages

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.FilteredPage
open AdvancedHomologicalAlgebra.MultiplicativePages

universe u v

namespace JointGeometry.FilteredPages

theorem pages : Specs.Pages.{v,u} := filtered_page_cohomology

theorem naturality : Specs.Naturality.{v,u} := filtered_page_functoriality

theorem convergence : Specs.Convergence.{v,u} := finite_filtration_convergence

open FiniteFiltrationConvergence in
theorem boundedConvergence : Specs.BoundedConvergence.{v,u} := by
  intro A _ _ K F a b hlo hhi D r hr p n
  have hs : Stabilized F r p n := by
    by_cases ha : p < a
    · apply stabilized_of_adjacent_eq
      rw [hlo (p+1) n (by omega), hlo p n (by omega)]
    by_cases hb : b ≤ p
    · apply stabilized_of_adjacent_eq
      rw [hhi (p+1) n (by omega), hhi p n hb]
    exact stabilized_of_bounds F r p n (hhi _ _ (by omega)) (hlo _ _ (by omega))
  exact ⟨hs, ⟨limitIso F D r p n hs⟩, fun h => differential_zero_of_stabilized F D r h p n hs⟩

theorem multiplicativeConvergence : Specs.MultiplicativeConvergence.{u,v} := multiplicative_pages

open Specs (FilteredPairing PagePairing classOf)

variable {R : Type u} [CommRing R]
variable {K L M : CochainComplex (ModuleCat.{v} R) ℤ}
variable {F : Filtration K} {G : Filtration L} {H : Filtration M}
variable (P : FilteredPairing F G H)

private theorem mul_cast_mem {p n s m a b : ℤ} (hp : p+s = a) (hn : n+m = b)
    {x : K.X n} {y : L.X m}
    (hx : x ∈ carrier (F.piece p n)) (hy : y ∈ carrier (G.piece s m)) :
    degreeCast hn (P.mul n m x y) ∈ carrier (H.piece a b) := by
  subst a
  subst b
  exact P.filtered p n s m x y hx hy

private theorem mul_almost (r p n s m : ℤ) (x : K.X n) (y : L.X m)
    (hx : x ∈ carrier (almost F r p n)) (hy : y ∈ carrier (almost G r s m)) :
    P.mul n m x y ∈ carrier (almost H r (p+s) (n+m)) := by
  obtain ⟨hx, hdx⟩ := (mem_almost_iff F r p n x).mp hx
  obtain ⟨hy, hdy⟩ := (mem_almost_iff G r s m y).mp hy
  apply (mem_almost_iff H r (p+s) (n+m) _).mpr
  refine ⟨P.filtered p n s m x y hx hy, ?_⟩
  rw [P.leibniz]
  exact Submodule.add_mem _
    (mul_cast_mem P (by omega) (by omega) hdx hy)
    (Submodule.smul_mem _ _ (mul_cast_mem P (by omega) (by omega) hx hdy))

private theorem cast_leibniz {i j k i' j' k' : ℤ}
    (hi : i+1 = i') (hj : j+1 = j') (hk : k+1 = k') (h : i+j = k)
    (x : K.X i) (y : L.X j) :
    M.d k k' (degreeCast h (P.mul i j x y)) =
      degreeCast (by omega : i'+j = k') (P.mul i' j (K.d i i' x) y) +
      sign (R := R) i • degreeCast (by omega : i+j' = k') (P.mul i j' x (L.d j j' y)) := by
  subst i'
  subst j'
  subst k'
  subst k
  exact P.leibniz i j x y

-- For the left denominator use the primitive u*y. Its Leibniz correction
-- u*dy lies in the next target step since (p-r+1)+(s+r)=p+s+1.
private theorem mul_denominator_first (r p n s m : ℤ) (x : K.X n) (y : L.X m)
    (hx : x ∈ carrier (almost F r p n)) (hy : y ∈ carrier (almost G r s m))
    (hz : x ∈ carrier (denominator F r p n)) :
    P.mul n m x y ∈ carrier (denominator H r (p+s) (n+m)) := by
  obtain ⟨u, hu, hdu, hxu⟩ := (mem_denominator_iff F r p n x hx).mp hz
  obtain ⟨hy₀, hdy⟩ := (mem_almost_iff G r s m y).mp hy
  let v : M.X (n+m-1) := degreeCast (by omega) (P.mul (n-1) m u y)
  let c : M.X (n+m) := degreeCast (by omega) (P.mul (n-1) (m+1) u (L.d m (m+1) y))
  have hv : v ∈ carrier (H.piece (p+s-r+1) (n+m-1)) :=
    mul_cast_mem P (by omega) (by omega) hu hy₀
  have hc : c ∈ carrier (H.piece (p+s+1) (n+m)) :=
    mul_cast_mem P (by omega) (by omega) hu hdy
  have hdv : M.d (n+m-1) (n+m) v =
      P.mul n m (K.d (n-1) n u) y + sign (R := R) (n-1) • c := by
    simpa only [degreeCast_rfl] using
      cast_leibniz P (by omega : (n-1)+1 = n) rfl (by omega : n+m-1+1 = n+m)
        (by omega : (n-1)+m = n+m-1) u y
  apply (mem_denominator_iff H r (p+s) (n+m) _ (mul_almost P r p n s m x y hx hy)).mpr
  refine ⟨v, hv, ?_, ?_⟩
  · rw [hdv]
    exact Submodule.add_mem _ (P.filtered p n s m _ y hdu hy₀)
      (Submodule.smul_mem _ _ (piece_mem_mono H (by omega) hc))
  · have hxy : P.mul n m (x - K.d (n-1) n u) y ∈ carrier (H.piece (p+s+1) (n+m)) := by
      simpa only [show p+1+s = p+s+1 by omega] using P.filtered (p+1) n s m _ y hxu hy₀
    rw [show P.mul n m x y - M.d (n+m-1) (n+m) v =
        P.mul n m (x - K.d (n-1) n u) y - sign (R := R) (n-1) • c by
      rw [hdv, map_sub, LinearMap.sub_apply]
      abel]
    exact Submodule.sub_mem _ hxy (Submodule.smul_mem _ _ hc)

-- For the right denominator the primitive has the cochain sign of x.
private theorem mul_denominator_second (r p n s m : ℤ) (x : K.X n) (y : L.X m)
    (hx : x ∈ carrier (almost F r p n)) (hy : y ∈ carrier (almost G r s m))
    (hz : y ∈ carrier (denominator G r s m)) :
    P.mul n m x y ∈ carrier (denominator H r (p+s) (n+m)) := by
  obtain ⟨u, hu, hdu, hyu⟩ := (mem_denominator_iff G r s m y hy).mp hz
  obtain ⟨hx₀, hdx⟩ := (mem_almost_iff F r p n x).mp hx
  let v : M.X (n+m-1) := sign (R := R) n • degreeCast (by omega) (P.mul n (m-1) x u)
  let c : M.X (n+m) := degreeCast (by omega) (P.mul (n+1) (m-1) (K.d n (n+1) x) u)
  have hv : v ∈ carrier (H.piece (p+s-r+1) (n+m-1)) :=
    Submodule.smul_mem _ _ (mul_cast_mem P (by omega) (by omega) hx₀ hu)
  have hc : c ∈ carrier (H.piece (p+s+1) (n+m)) :=
    mul_cast_mem P (by omega) (by omega) hdx hu
  have hdv : M.d (n+m-1) (n+m) v =
      sign (R := R) n • c + P.mul n m x (L.d (m-1) m u) := by
    have h := cast_leibniz P rfl (by omega : (m-1)+1 = m) (by omega : n+m-1+1 = n+m)
      (by omega : n+(m-1) = n+m-1) x u
    simp only [degreeCast_rfl] at h
    dsimp only [v]
    rw [map_smul, h, smul_add, smul_smul, sign_sq, one_smul]
  apply (mem_denominator_iff H r (p+s) (n+m) _ (mul_almost P r p n s m x y hx hy)).mpr
  refine ⟨v, hv, ?_, ?_⟩
  · rw [hdv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (piece_mem_mono H (by omega) hc))
      (P.filtered p n s m x _ hx₀ hdu)
  · have hxy : P.mul n m x (y - L.d (m-1) m u) ∈ carrier (H.piece (p+s+1) (n+m)) := by
      simpa only [show p+(s+1) = p+s+1 by omega] using P.filtered p n (s+1) m x _ hx₀ hyu
    rw [show P.mul n m x y - M.d (n+m-1) (n+m) v =
        P.mul n m x (y - L.d (m-1) m u) - sign (R := R) n • c by
      rw [hdv, map_sub]
      abel]
    exact Submodule.sub_mem _ hxy (Submodule.smul_mem _ _ hc)

private def liftPairing (r p n s m : ℤ) :
    (almost F r p n : ModuleCat R) →ₗ[R] (almost G r s m : ModuleCat R) →ₗ[R]
      (almost H r (p+s) (n+m) : ModuleCat R) :=
  restrictBilinear _ _ _ (P.mul n m) (mul_almost P r p n s m)

@[simp] private theorem liftPairing_arrow (r p n s m : ℤ)
    (x : (almost F r p n : ModuleCat R)) (y : (almost G r s m : ModuleCat R)) :
    (almost H r (p+s) (n+m)).arrow (liftPairing P r p n s m x y) =
      P.mul n m ((almost F r p n).arrow x) ((almost G r s m).arrow y) :=
  restrictBilinear_arrow _ _ _ _ _ _ _

variable (D : F03Specs.PageData F) (E : F03Specs.PageData G) (I : F03Specs.PageData H)

private theorem classOf_surjective {J : CochainComplex (ModuleCat.{v} R) ℤ}
    {Jf : Filtration J} (A : F03Specs.PageData Jf) (r p n : ℤ) :
    Function.Surjective (classOf A r p n) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

private def pageProduct (r p n s m : ℤ) :
    Specs.object D r p n →ₗ[R] Specs.object E r s m →ₗ[R] Specs.object I r (p+s) (n+m) := by
  let b := (liftPairing P r p n s m).compr₂ (classOf I r (p+s) (n+m)).hom
  refine descendBilinear (classOf D r p n).hom (classOf E r s m).hom
    (classOf_surjective D r p n) (classOf_surjective E r s m) b ?_ ?_
  · intro x hx
    ext y
    change classOf I r (p+s) (n+m) (liftPairing P r p n s m x y) = 0
    apply (toPage_eq_zero_iff H r (p+s) (n+m) _ _).mpr
    rw [liftPairing_arrow]
    exact mul_denominator_first P r p n s m _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      ((toPage_eq_zero_iff F r p n _ x).mp hx)
  · intro y hy
    ext x
    change classOf I r (p+s) (n+m) (liftPairing P r p n s m x y) = 0
    apply (toPage_eq_zero_iff H r (p+s) (n+m) _ _).mpr
    rw [liftPairing_arrow]
    exact mul_denominator_second P r p n s m _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      ((toPage_eq_zero_iff G r s m _ y).mp hy)

@[simp] private theorem pageProduct_classOf (r p n s m : ℤ)
    (x : (almost F r p n : ModuleCat R)) (y : (almost G r s m : ModuleCat R)) :
    pageProduct P D E I r p n s m (classOf D r p n x) (classOf E r s m y) =
      classOf I r (p+s) (n+m) (liftPairing P r p n s m x y) := by
  unfold pageProduct
  exact descendBilinear_apply _ _ _ _ _ _ _ x y

/-- The bilinear product of representatives descends to the page quotients. -/
def pagePairing : PagePairing P D E I where
  mul r _ := pageProduct P D E I r
  representative r _ p n s m x y :=
    ⟨liftPairing P r p n s m x y, liftPairing_arrow P r p n s m x y,
      pageProduct_classOf P D E I r p n s m x y⟩
  leibniz r hr p n s m x y := by
    obtain ⟨x, rfl⟩ := classOf_surjective D r p n x
    obtain ⟨y, rfl⟩ := classOf_surjective E r s m y
    simp only [pageProduct_classOf, differential_toPage, reindex_toPage]
    rw [← map_smul, ← map_add]
    congr 1
    apply (ModuleCat.mono_iff_injective (almost H r ((p+s)+r) (n+m+1)).arrow).mp inferInstance
    simp only [map_add, map_smul, almostReindex_arrow, liftPairing_arrow, restriction_arrow_apply]
    exact P.leibniz n m _ _

theorem pairings : Specs.Pairings.{u,v} := by
  intro R _ K L M F G H P D E I
  exact ⟨pagePairing P D E I⟩

end JointGeometry.FilteredPages
