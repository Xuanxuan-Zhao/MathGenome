import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C04_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMixedFaces
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyApprox

open MeasureTheory Filter Topology
open scoped Pointwise
universe u v
namespace A056.Geometry

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m n : ℕ}

private def NonnegativeIn (d : ℕ) : Prop :=
  ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W], Module.finrank ℝ W = d →
    ∀ K : Fin d → ConvexBody W, 0 ≤ mixedVolume K

private theorem polyFirst (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    (ih : NonnegativeIn.{u} m) (P : Fin m → ConvexBody V)
    (hp : ∀ i, IsPolytope (P i : Set V) ∧ (interior (P i : Set V)).Nonempty)
    {A B : ConvexBody V} (hab : A ≤ B) (ha : IsPolytope (A : Set V))
    (hb : IsPolytope (B : Set V)) :
    mixedVolume (Fin.cons A P) ≤ mixedVolume (Fin.cons B P) := by
  classical
  let i : Fin m := ⟨0, hm⟩
  have : Nonempty (Fin m) := ⟨i⟩
  have hi : (interior ((∑ j, P j : ConvexBody V) : Set V)).Nonempty := by
    rw [← Finset.sum_erase_add _ P (Finset.mem_univ i)]
    exact ((∑ j ∈ Finset.univ.erase i, P j).nonempty.add (hp i).2).mono
      subset_interior_add_right
  have hpoly := fun j => (hp j).1
  obtain ⟨F, _, _, hf⟩ := mixedVolume_faces hd hm P hpoly hi
  let : Fintype (facetNormals (∑ j, P j)) :=
    (weighted_sum_facets P hpoly hi (fun _ => 1) (fun _ => one_pos)).2.2.fintype
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < ((m+1 : ℕ) : ℝ) by positivity)
  rw [hf A ha, hf B hb, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right
    ((le_iff_support A B).mp hab w) ?_
  have : Fact (Module.finrank ℝ V = m + 1) := ⟨hd⟩
  exact ih (Submodule.finrank_orthogonal_span_singleton (show (w : V) ≠ 0 by
    intro h
    simpa [h] using w.property.1)) (F w)

private theorem firstMono (hd : Module.finrank ℝ V = m + 1)
    (ih : NonnegativeIn.{u} m) (P : Fin m → ConvexBody V)
    {A B : ConvexBody V} (hab : A ≤ B) :
    mixedVolume (Fin.cons A P) ≤ mixedVolume (Fin.cons B P) := by
  by_cases hm : m = 0
  · subst m
    have e (X : ConvexBody V) : Fin.cons X P = (fun _ : Fin 1 => X) := by
      funext i
      rw [show i = 0 by omega, Fin.cons_zero]
    rw [e A, e B, mixedVolume_diagonal hd, mixedVolume_diagonal hd]
    exact measureReal_mono hab B.isCompact.measure_lt_top.ne
  obtain ⟨X,Y,h,tX,tY⟩ := exists_nested_polytopes hab
  choose Q hQ tQ using fun i => exists_polytopes_withInterior (P i)
  let R (k : ℕ) (i : Fin m) := Q i k
  have lim {Z : ℕ → ConvexBody V} {C : ConvexBody V} (t : Tendsto Z atTop (𝓝 C)) :
      Tendsto (fun k => mixedVolume (Fin.cons (Z k) (R k))) atTop
        (𝓝 (mixedVolume (Fin.cons C P))) := by
    have tc : Tendsto (fun k => (Fin.cons (Z k) (R k) : Fin (m+1) → ConvexBody V))
        atTop (𝓝 (Fin.cons C P)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using t
      | succ j => simp only [Fin.cons_succ, R]; exact tQ j
    exact ((continuous_mixedVolume hd).tendsto (Fin.cons C P)).comp tc
  exact le_of_tendsto_of_tendsto' (lim tX) (lim tY) fun k =>
    polyFirst hd (Nat.one_le_iff_ne_zero.mpr hm) ih (R k) (fun i => hQ i k)
      (h k).1 (h k).2.1 (h k).2.2.2.1

private theorem nonnegIn (d : ℕ) : NonnegativeIn.{u} d := by
  induction d with
  | zero =>
    intro W _ _ _ _ _ hd K
    rw [mixedVolume_zero hd K]
    exact zero_le_one
  | succ m ih =>
    intro W _ _ _ _ _ hd K
    obtain ⟨A,P,rfl⟩ := Fin.exists_cons K
    obtain ⟨x,hx⟩ := A.nonempty
    let S : ConvexBody W :=
      ⟨{x}, convex_singleton x, isCompact_singleton, Set.singleton_nonempty x⟩
    have hs : S ≤ A := Set.singleton_subset_iff.mpr hx
    refine le_trans ?_ (firstMono hd ih P hs)
    have tr := mixedVolume_translate hd (Fin.cons 0 P) (Fin.cons S P)
      (Fin.cons x (fun _ => 0)) (by
        intro j
        cases j using Fin.cases with
        | zero =>
          change ({x} : Set W) = (fun y => y + x) '' ({0} : Set W)
          simp
        | succ i => simp only [Fin.cons_succ, add_zero, Set.image_id'])
    rw [tr]
    have h := mixedVolume_add hd (Fin.cons A P) 0 0 0
    rw [zero_add, Fin.update_cons_zero] at h
    exact le_of_eq (add_left_cancel (show mixedVolume (Fin.cons 0 P) + 0 =
      mixedVolume (Fin.cons 0 P) + mixedVolume (Fin.cons 0 P) by rw [add_zero]; exact h))

theorem mixedVolume_nonneg (hd : Module.finrank ℝ V = n) (K : Fin n → ConvexBody V) :
    0 ≤ mixedVolume K := nonnegIn n hd K

private theorem singleMono (hd : Module.finrank ℝ V = n) (K L : Fin n → ConvexBody V)
    (i : Fin n) (h : K i ≤ L i) (eq : ∀ j, j ≠ i → K j = L j) :
    mixedVolume K ≤ mixedVolume L := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e := Equiv.swap (0 : Fin (m+1)) i
    have he : e 0 = i := Equiv.swap_apply_left _ _
    have ht : Fin.tail (K ∘ e) = Fin.tail (L ∘ e) := by
      funext j
      exact eq (e j.succ) (by rw [← he]; exact e.injective.ne (Fin.succ_ne_zero _))
    have q := firstMono hd (nonnegIn m) (Fin.tail (K ∘ e))
      (A := (K ∘ e) 0) (B := (L ∘ e) 0) (by simpa only [Function.comp_apply, he] using h)
    rw [Fin.cons_self_tail, ht, Fin.cons_self_tail,
      mixedVolume_symmetric hd, mixedVolume_symmetric hd] at q
    exact q

theorem mixedVolume_mono (hd : Module.finrank ℝ V = n) (K L : Fin n → ConvexBody V)
    (h : K ≤ L) : mixedVolume K ≤ mixedVolume L := by
  let M (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then L i else K i
  have aux (s : Finset (Fin n)) : mixedVolume K ≤ mixedVolume (M s) := by
    induction s using Finset.induction_on with
    | empty => simp [M]
    | @insert i s hi ih =>
      refine ih.trans (singleMono hd _ _ i ?_ ?_)
      · simpa [M, hi] using h i
      · intro j hj
        simp [M, hj]
  simpa [M] using aux Finset.univ

theorem minkowski : C04_05Spec.minkowski.{u,v} :=
  ⟨@mixedVolume_symmetric, @mixedVolume_expansion, @mixedVolume_unique,
   @continuous_mixedVolume, @mixedVolume_rigidMotion, @mixedVolume_translate,
   @mixedVolume_add, @mixedVolume_smul, @mixedVolume_nonneg, @mixedVolume_mono,
   @mixedVolume_diagonal, @mixedVolume_zero, mixedVolume_faces⟩

end A056.Geometry
