import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ElementaryGroups
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.StableSteinbergPresentation

/-! The Steinberg groups of finite rank, their stable comparison, and the maps on K₂. -/

noncomputable section

universe u v w z

namespace KTheoryFoundations

open ALG02GroupTheory.Extensions
open scoped commutatorElement

variable {R : Type u} {S : Type v} {T : Type w} [Ring R] [Ring S] [Ring T]

abbrev FiniteSteinberg := Specs.SteinbergPresentation.FiniteSteinberg
abbrev FiniteSteinbergLimit := Specs.SteinbergPresentation.FiniteSteinbergLimit
abbrev Steinberg := Specs.SteinbergPresentation.Steinberg
abbrev K₂ := Specs.SteinbergPresentation.K₂

namespace FiniteSteinberg

abbrev Generator := Specs.SteinbergPresentation.FiniteGenerator
abbrev relators (R : Type u) [Ring R] (n : ℕ) := Specs.SteinbergPresentation.finiteRelators R n
abbrev generator {n : ℕ} (g : Generator R n) : FiniteSteinberg R n :=
  Specs.SteinbergPresentation.finiteGenerator g
abbrev stabilize {n m : ℕ} (h : n ≤ m) : FiniteSteinberg R n →* FiniteSteinberg R m :=
  Specs.SteinbergPresentation.stabilize h

variable {n : ℕ}

@[simp]
theorem stabilize_generator {m : ℕ} (h : n ≤ m) (g : Generator R n) :
    stabilize h (generator g) = generator (g.castLE h) :=
  Specs.SteinbergPresentation.stabilize_generator h g

private theorem relator_eq_one {r : FreeGroup (Generator R n)} (hr : r ∈ relators R n) :
    PresentedGroup.mk (relators R n) r = 1 :=
  PresentedGroup.one_of_mem hr

private theorem mk_of (g : Generator R n) :
    PresentedGroup.mk (relators R n) (FreeGroup.of g) = generator g := rfl

@[simp]
theorem generator_add (i j : Fin n) (hij : i ≠ j) (a b : R) :
    generator ⟨i, j, hij, a⟩ * generator ⟨i, j, hij, b⟩ = generator ⟨i, j, hij, a + b⟩ := by
  apply eq_of_mul_inv_eq_one
  simpa only [map_mul, map_inv, mk_of] using
    relator_eq_one (Specs.SteinbergPresentation.IsFiniteRelator.add hij a b)

theorem generator_disjoint (g h : Generator R n) (hjk : g.col ≠ h.row) (hil : g.row ≠ h.col) :
    ⁅generator g, generator h⁆ = 1 := by
  simpa only [map_commutatorElement, mk_of] using
    relator_eq_one (Specs.SteinbergPresentation.IsFiniteRelator.disjoint g h hjk hil)

theorem generator_chain (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    ⁅generator ⟨i, j, hij, a⟩, generator ⟨j, k, hjk, b⟩⁆ = generator ⟨i, k, hik, a * b⟩ := by
  apply eq_of_mul_inv_eq_one
  simpa only [map_mul, map_inv, map_commutatorElement, mk_of] using
    relator_eq_one (Specs.SteinbergPresentation.IsFiniteRelator.chain hij hjk hik a b)

theorem generator_reverse_chain (i j k : Fin n) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (a b : R) :
    ⁅generator ⟨i, j, hij, a⟩, generator ⟨k, i, hki, b⟩⁆ = generator ⟨k, j, hkj, -(b * a)⟩ := by
  have hzero : generator (⟨k, j, hkj, 0⟩ : Generator R n) = 1 := by
    have h := generator_add k j hkj (0 : R) 0
    rw [add_zero] at h
    exact mul_left_cancel (h.trans (mul_one _).symm)
  have hneg := generator_add k j hkj (b * a) (-(b * a))
  rw [add_neg_cancel, hzero] at hneg
  rw [← commutatorElement_inv, generator_chain k i j hki hij hkj b a]
  exact inv_eq_of_mul_eq_one_right hneg

/-- A family of elements that kills the finite relators has a unique extension. -/
theorem existsUnique_lift {G : Type z} [Group G] (x : Generator R n → G)
    (hx : ∀ r ∈ relators R n, FreeGroup.lift x r = 1) :
    ∃! f : FiniteSteinberg R n →* G, ∀ g, f (generator g) = x g :=
  ⟨PresentedGroup.toGroup hx, fun _ => PresentedGroup.toGroup.of hx,
    fun _ h => PresentedGroup.ext fun g => (h g).trans (PresentedGroup.toGroup.of hx).symm⟩

abbrev toStable (n : ℕ) : FiniteSteinberg R n →* Steinberg R :=
  Specs.SteinbergPresentation.toStable n

@[simp]
theorem toStable_generator {n : ℕ}
    (g : Generator R n) :
    toStable n (generator g) = StableSteinberg.generator g.toStable :=
  Specs.SteinbergPresentation.toStable_generator g

end FiniteSteinberg

namespace Steinberg

abbrev generator (g : ElementaryGenerator R) : Steinberg R :=
  Specs.SteinbergPresentation.generator g
abbrev toElementary : Steinberg R →* Elementary R := Specs.SteinbergPresentation.toElementary

@[simp]
theorem toElementary_generator (g : ElementaryGenerator R) :
    toElementary (generator g) = elementary g :=
  StableSteinberg.toElementary_generator g

theorem toElementary_surjective : Function.Surjective (toElementary (R := R)) :=
  StableSteinberg.toElementary_surjective

end Steinberg

namespace FiniteSteinbergLimit

open FiniteSteinberg (Generator stabilize)

abbrev ofStage (n : ℕ) : FiniteSteinberg R (n + 3) →* FiniteSteinbergLimit R :=
  Specs.SteinbergPresentation.ofStage n
abbrev toStable : FiniteSteinbergLimit R →* Steinberg R :=
  Specs.SteinbergPresentation.limitToStable

@[simp]
theorem ofStage_stabilize {n m : ℕ} (h : n ≤ m) (x : FiniteSteinberg R (n + 3)) :
    ofStage m (stabilize (Nat.add_le_add_right h 3) x) = ofStage n x :=
  DirectLimit.mk_apply (F := fun k => FiniteSteinberg R (k + 3))
    (f := fun _ _ h => Specs.SteinbergPresentation.stageMap (R := R) h) n m x h

@[simp]
theorem toStable_ofStage (n : ℕ) (x : FiniteSteinberg R (n + 3)) :
    toStable (ofStage n x) = FiniteSteinberg.toStable (n + 3) x := rfl

private def finiteRoot (g : ElementaryGenerator R) (n : ℕ)
    (hi : g.row < n + 3) (hj : g.col < n + 3) : Generator R (n + 3) :=
  ⟨⟨g.row, hi⟩, ⟨g.col, hj⟩, fun e => g.distinct (congrArg Fin.val e), g.coeff⟩

private theorem ofStage_finiteRoot_eq (g : ElementaryGenerator R) {n m : ℕ} (h : n ≤ m)
    (hi : g.row < n + 3) (hj : g.col < n + 3)
    (hi' : g.row < m + 3) (hj' : g.col < m + 3) :
    ofStage n (FiniteSteinberg.generator (finiteRoot g n hi hj)) =
      ofStage m (FiniteSteinberg.generator (finiteRoot g m hi' hj')) := by
  rw [← ofStage_stabilize h, FiniteSteinberg.stabilize_generator]
  rfl

private def stableRoot (g : ElementaryGenerator R) : FiniteSteinbergLimit R :=
  let n := max g.row g.col
  ofStage n (FiniteSteinberg.generator (finiteRoot g n (by dsimp [n]; omega) (by dsimp [n]; omega)))

private theorem stableRoot_eq (g : ElementaryGenerator R) (n : ℕ)
    (hi : g.row < n + 3) (hj : g.col < n + 3) :
    stableRoot g = ofStage n (FiniteSteinberg.generator (finiteRoot g n hi hj)) := by
  let m := max g.row g.col
  unfold stableRoot
  change ofStage m _ = _
  calc
    _ = ofStage (max m n) (FiniteSteinberg.generator
          (finiteRoot g (max m n) (by dsimp [m]; omega) (by dsimp [m]; omega))) :=
        ofStage_finiteRoot_eq g (le_max_left m n) _ _ _ _
    _ = _ := (ofStage_finiteRoot_eq g (le_max_right m n) hi hj _ _).symm

/-- Each stable relation can be verified in one stage containing all of its indices. -/
private theorem stableRoot_relations : StableSteinberg.SatisfiesRelations (stableRoot (R := R)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij a b
    let n := max i j
    have hi : i < n + 3 := by dsimp [n]; omega
    have hj : j < n + 3 := by dsimp [n]; omega
    rw [stableRoot_eq ⟨i, j, hij, a⟩ n hi hj, stableRoot_eq ⟨i, j, hij, b⟩ n hi hj,
      stableRoot_eq ⟨i, j, hij, a + b⟩ n hi hj, ← map_mul]
    exact congrArg (ofStage n) (FiniteSteinberg.generator_add ⟨i, hi⟩ ⟨j, hj⟩ _ a b)
  · intro g h hjk hil
    let n := max (max g.row g.col) (max h.row h.col)
    have hg₁ : g.row < n + 3 := by dsimp [n]; omega
    have hg₂ : g.col < n + 3 := by dsimp [n]; omega
    have hh₁ : h.row < n + 3 := by dsimp [n]; omega
    have hh₂ : h.col < n + 3 := by dsimp [n]; omega
    rw [stableRoot_eq g n hg₁ hg₂, stableRoot_eq h n hh₁ hh₂, ← map_commutatorElement, ← map_one (ofStage n)]
    apply congrArg (ofStage n)
    exact FiniteSteinberg.generator_disjoint _ _
      (fun e => hjk (congrArg Fin.val e)) (fun e => hil (congrArg Fin.val e))
  · intro i j k hij hjk hik a b
    let n := max (max i j) k
    have hi : i < n + 3 := by dsimp [n]; omega
    have hj : j < n + 3 := by dsimp [n]; omega
    have hk : k < n + 3 := by dsimp [n]; omega
    rw [stableRoot_eq ⟨i, j, hij, a⟩ n hi hj, stableRoot_eq ⟨j, k, hjk, b⟩ n hj hk,
      stableRoot_eq ⟨i, k, hik, a * b⟩ n hi hk, ← map_commutatorElement]
    exact congrArg (ofStage n) (FiniteSteinberg.generator_chain ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ _ _ _ a b)

private def fromStable : Steinberg R →* FiniteSteinbergLimit R :=
  StableSteinberg.lift stableRoot_relations

private theorem toStable_fromStable :
    (toStable (R := R)).comp fromStable = MonoidHom.id (Steinberg R) := by
  apply StableSteinberg.hom_ext
  intro g
  change toStable (fromStable (StableSteinberg.generator g)) = StableSteinberg.generator g
  rw [show fromStable (StableSteinberg.generator g) = stableRoot g from StableSteinberg.lift_generator _ g]
  simp only [stableRoot, toStable_ofStage, FiniteSteinberg.toStable_generator]
  cases g
  rfl

private theorem fromStable_toStable :
    (fromStable (R := R)).comp toStable = MonoidHom.id (FiniteSteinbergLimit R) := by
  apply MonoidHom.ext
  apply DirectLimit.induction
  intro n x
  change fromStable (toStable (ofStage n x)) = ofStage n x
  rw [toStable_ofStage]
  have hh : fromStable.comp (FiniteSteinberg.toStable (R := R) (n + 3)) = ofStage n := by
    apply PresentedGroup.ext
    intro g
    change fromStable (FiniteSteinberg.toStable _ (FiniteSteinberg.generator g)) = _
    rw [FiniteSteinberg.toStable_generator]
    change StableSteinberg.lift stableRoot_relations (StableSteinberg.generator g.toStable) = _
    rw [StableSteinberg.lift_generator, stableRoot_eq g.toStable n g.row.isLt g.col.isLt]
    cases g
    rfl
  exact DFunLike.congr_fun hh x

theorem toStable_bijective : Function.Bijective (toStable (R := R)) :=
  ⟨(show Function.LeftInverse (fromStable (R := R)) toStable from
      DFunLike.congr_fun fromStable_toStable).injective,
    (show Function.RightInverse (fromStable (R := R)) toStable from
      DFunLike.congr_fun toStable_fromStable).surjective⟩

/-- The stable Steinberg presentation is the colimit of the finite presentations. -/
def stableEquiv : FiniteSteinbergLimit R ≃* Steinberg R :=
  MulEquiv.ofBijective toStable toStable_bijective

@[simp]
theorem stableEquiv_generator (n : ℕ) (g : Generator R (n + 3)) :
    stableEquiv (ofStage n (FiniteSteinberg.generator g)) = Steinberg.generator g.toStable := by
  change toStable (ofStage n (FiniteSteinberg.generator g)) = _
  rw [toStable_ofStage, FiniteSteinberg.toStable_generator]


theorem exists_stableEquiv :
    ∃ e : FiniteSteinbergLimit R ≃* Steinberg R, ∀ (n : ℕ) (g : Generator R (n + 3)),
      e (ofStage n (FiniteSteinberg.generator g)) = Steinberg.generator g.toStable :=
  ⟨stableEquiv, stableEquiv_generator⟩

end FiniteSteinbergLimit

namespace Elementary

/-- Restrict the entrywise stable matrix map to the elementary subgroup. -/
def map (f : R →+* S) : Elementary R →* Elementary S :=
  ((StableGL.map f).comp (ElementarySubgroup R).subtype).codRestrict (ElementarySubgroup S)
    (fun x => StableGL.map_elementarySubgroup f
      (Subgroup.mem_map_of_mem (StableGL.map f) x.property))

@[simp]
theorem map_coe (f : R →+* S) (x : Elementary R) : (map f x : StableGL S) = StableGL.map f x := rfl

@[simp]
theorem map_elementary (f : R →+* S) (g : ElementaryGenerator R) :
    map f (elementary g) = elementary ⟨g.row, g.col, g.distinct, f g.coeff⟩ :=
  Subtype.ext (StableGL.map_transvection f g)

@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (Elementary R) := by
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun (StableGL.map_id R) (x : StableGL R)

theorem map_comp (f : R →+* S) (g : S →+* T) : map (g.comp f) = (map g).comp (map f) := by
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun (StableGL.map_comp f g) (x : StableGL R)

end Elementary

namespace Steinberg

/-- Apply a unital ring homomorphism to the coefficient of every generator. -/
abbrev map (f : R →+* S) : Steinberg R →* Steinberg S :=
  Specs.SteinbergPresentation.steinbergMap f

@[simp]
theorem map_generator (f : R →+* S) (g : ElementaryGenerator R) :
    map f (generator g) = generator ⟨g.row, g.col, g.distinct, f g.coeff⟩ :=
  Specs.SteinbergPresentation.steinbergMap_generator f g

@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (Steinberg R) := by
  apply StableSteinberg.hom_ext
  intro g
  change map (RingHom.id R) (generator g) = generator g
  rw [map_generator]
  cases g
  rfl

theorem map_comp (f : R →+* S) (g : S →+* T) : map (g.comp f) = (map g).comp (map f) := by
  apply StableSteinberg.hom_ext
  intro x
  change map (g.comp f) (generator x) = map g (map f (generator x))
  simp only [map_generator]
  rfl

theorem toElementary_natural (f : R →+* S) :
    (toElementary (R := S)).comp (map f) = (Elementary.map f).comp toElementary := by
  apply StableSteinberg.hom_ext
  intro g
  change toElementary (map f (generator g)) = Elementary.map f (toElementary (generator g))
  rw [map_generator, toElementary_generator, toElementary_generator, Elementary.map_elementary]

end Steinberg

namespace K₂

theorem eq_ker (R : Type u) [Ring R] : K₂ R = (Steinberg.toElementary (R := R)).ker := rfl

/-- The induced map on the kernel of the Steinberg projection. -/
abbrev map (f : R →+* S) : K₂ R →* K₂ S :=
  Specs.SteinbergPresentation.k₂Map f

@[simp]
theorem map_coe (f : R →+* S) (x : K₂ R) :
    (map f x : Steinberg S) = Steinberg.map f x := rfl

@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (K₂ R) := by
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun (Steinberg.map_id (R := R)) (x : Steinberg R)

theorem map_comp (f : R →+* S) (g : S →+* T) : map (g.comp f) = (map g).comp (map f) := by
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun (Steinberg.map_comp f g) (x : Steinberg R)

end K₂

end KTheoryFoundations
