import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.MultiplicativePages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressiveActualPages

noncomputable section

open CategoryTheory CategoryTheory.Limits AdvancedHomologicalAlgebra
open scoped DirectSum TensorProduct

universe u

namespace JointGeometry.TransgressiveActualPages

open JointGeometry.TransgressiveActualPages.Specs
open JointGeometry.ComparisonPages (length Pages)
open JointGeometry.EMSpaces.Specs (F₂)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
set_option maxHeartbeats 700000

section ComparisonAdapter

open CategoryTheory CategoryTheory.Limits
open JointGeometry.ComparisonPages (length Pages)

variable {k : Type} [Field k]
variable (T : ℕ → ℤ → ℤ → ModuleCat.{u} k)
variable (d : ∀ r p q a b, T r p q →ₗ[k] T r a b)

private abbrev centered
    (square : ∀ r p q, (d r p q (p + length r) (q + 1 - length r)).comp
      (d r (p - length r) (q - 1 + length r) p q) = 0)
    (r : ℕ) (p q : ℤ) : ShortComplex (ModuleCat.{u} k) :=
  ModuleCat.shortComplexOfCompEqZero _ _ (square r p q)

variable (square : ∀ r p q, (d r p q (p + length r) (q + 1 - length r)).comp
  (d r (p - length r) (q - 1 + length r) p q) = 0)

private def nextMap (r : ℕ) (p q : ℤ)
    (j : (centered T d square r p q).homology ≅ T (r+1) p q) :
    LinearMap.ker (d r p q (p + length r) (q + 1 - length r)) →ₗ[k] T (r+1) p q :=
  ((centered T d square r p q).moduleCatCyclesIso.inv ≫
    (centered T d square r p q).homologyπ ≫ j.hom).hom

private theorem nextMap_surjective (r : ℕ) (p q : ℤ)
    (j : (centered T d square r p q).homology ≅ T (r+1) p q) :
    Function.Surjective (nextMap T d square r p q j) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

private theorem nextMap_eq_zero (r : ℕ) (p q : ℤ)
    (j : (centered T d square r p q).homology ≅ T (r+1) p q)
    (x : LinearMap.ker (d r p q (p + length r) (q + 1 - length r))) :
    nextMap T d square r p q j x = 0 ↔
      ∃ y : T r (p - length r) (q - 1 + length r),
        d r (p - length r) (q - 1 + length r) p q y = x.val := by
  let S := centered T d square r p q
  have h₁ := (ModuleCat.mono_iff_injective j.hom).mp inferInstance
  have h₂ := (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  have h₃ : S.homologyι (S.homologyπ (S.moduleCatCyclesIso.inv x)) = S.pOpcycles x.val := by
    change (S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ S.homologyι) x = _
    rw [ShortComplex.homology_π_ι, ← Category.assoc, S.moduleCatCyclesIso_inv_iCycles]
    rfl
  change j.hom (S.homologyπ (S.moduleCatCyclesIso.inv x)) = 0 ↔ _
  calc
    _ ↔ S.homologyπ (S.moduleCatCyclesIso.inv x) = 0 := by
      constructor
      · intro h
        apply h₁
        simpa using h
      · intro h
        simp [h]
    _ ↔ S.pOpcycles x.val = 0 := by
      rw [← h₃]
      constructor
      · intro h
        simp [h]
      · intro h
        apply h₂
        simpa using h
    _ ↔ _ := S.moduleCat_pOpcycles_eq_zero_iff _


/-- Present the short-complex homology of each page using the additive
cycle quotients required by the base-row comparison. -/
private abbrev pagesOfHomology
    (outside : ∀ r p q, p < 0 ∨ q < 0 → Subsingleton (T r p q))
    (shape : ∀ r p q a b, (a ≠ p + length r ∨ b ≠ q + 1 - length r) → d r p q a b = 0)
    (j : ∀ r p q, (centered T d square r p q).homology ≅ T (r+1) p q) :
    Pages.{0,u} k where
  term := T
  zeroOutside := outside
  d := d
  shape := shape
  next r p q := nextMap T d square r p q (j r p q)
  next_surjective r p q := nextMap_surjective T d square r p q (j r p q)
  boundary_is_cycle r p q y := LinearMap.congr_fun (square r p q) y
  next_eq_zero r p q := nextMap_eq_zero T d square r p q (j r p q)

end ComparisonAdapter

section TotalDegreeComparison

open CategoryTheory
open JointGeometry.ComparisonPages (length Pages)

variable {k : Type} [Field k]

private abbrev toTotal (z : ℤ × ℤ) : ℤ × ℤ := (z.1, z.1 + z.2)

private abbrev totalShift (r : ℕ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 + length r, z.2 + 1)

private abbrev pqShift (r : ℕ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 + length r, z.2 + 1 - length r)

private theorem shift_toTotal (r : ℕ) (z : ℤ × ℤ) :
    totalShift r (toTotal z) = toTotal (pqShift r z) := by
  apply Prod.ext
  · rfl
  · dsimp [totalShift, toTotal, pqShift]; omega

private abbrev centeredPrevious (r : ℕ) (p q : ℤ) : ℤ × ℤ :=
  (p - length r, q - 1 + length r)

private theorem shift_previous (r : ℕ) (p q : ℤ) :
    pqShift r (centeredPrevious r p q) = (p,q) := by
  apply Prod.ext <;> dsimp [pqShift, centeredPrevious] <;> omega

variable (T : ℕ → ℤ × ℤ → ModuleCat.{u} k)
variable (d : ∀ r z, T r z ⟶ T r (totalShift r z))

private abbrev pqTerm (r : ℕ) (p q : ℤ) := T r (toTotal (p,q))

private def canonicalD (r : ℕ) (z : ℤ × ℤ) :
    T r (toTotal z) ⟶ T r (toTotal (pqShift r z)) :=
  d r (toTotal z) ≫ eqToHom (congrArg (T r) (shift_toTotal r z))

private def pqD (r : ℕ) (p q a b : ℤ) : pqTerm T r p q →ₗ[k] pqTerm T r a b :=
  if h : pqShift r (p,q) = (a,b) then
    (canonicalD T d r (p,q) ≫ eqToHom (congrArg (T r ∘ toTotal) h)).hom
  else 0

private theorem pqD_out (r : ℕ) (p q : ℤ) :
    ModuleCat.ofHom (pqD T d r p q (p + length r) (q + 1 - length r)) =
      canonicalD T d r (p,q) := by
  have h : pqShift r (p,q) = (p + length r, q + 1 - length r) := rfl
  rw [pqD, dite_eq_left h]
  change canonicalD T d r (p,q) ≫ eqToHom rfl = _
  simp

private theorem pqD_in (r : ℕ) (p q : ℤ) :
    ModuleCat.ofHom (pqD T d r (p-length r) (q-1+length r) p q) =
      canonicalD T d r (centeredPrevious r p q) ≫
        eqToHom (congrArg (T r ∘ toTotal) (shift_previous r p q)) := by
  unfold pqD
  rw [dite_eq_left (shift_previous r p q)]
  rfl

variable (sq : ∀ r z, d r z ≫ d r (totalShift r z) = 0)

include sq in
private theorem canonicalD_square (r : ℕ) (z : ℤ × ℤ) :
    canonicalD T d r z ≫ canonicalD T d r (pqShift r z) = 0 := by
  let h := shift_toTotal r z
  unfold canonicalD
  simp only [Category.assoc]
  rw [← eqToHom_naturality_assoc (d r) h, ← Category.assoc, sq r (toTotal z)]
  simp

include sq in
private theorem pqD_square (r : ℕ) (p q : ℤ) :
    (pqD T d r p q (p + length r) (q + 1 - length r)).comp
      (pqD T d r (p - length r) (q - 1 + length r) p q) = 0 := by
  suffices h : ModuleCat.ofHom (pqD T d r (p - length r) (q - 1 + length r) p q) ≫
      ModuleCat.ofHom (pqD T d r p q (p + length r) (q + 1 - length r)) = 0 by
    exact congrArg (fun f => f.hom) h
  rw [pqD_out, pqD_in, Category.assoc,
    ← eqToHom_naturality (canonicalD T d r) (shift_previous r p q),
    ← Category.assoc, canonicalD_square T d sq]
  simp


private abbrev totalShort (r : ℕ) (z : ℤ × ℤ) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (d r z) (d r (totalShift r z)) (sq r z)

private theorem toTotal_previous_shift (r : ℕ) (p q : ℤ) :
    totalShift r (toTotal (centeredPrevious r p q)) = toTotal (p,q) :=
  (shift_toTotal _ _).trans (congrArg toTotal (shift_previous r p q))

private def pqShortIso (r : ℕ) (p q : ℤ) :
    totalShort T d sq r (toTotal (centeredPrevious r p q)) ≅
      centered (pqTerm T) (pqD T d) (pqD_square T d sq) r p q := by
  let h := toTotal_previous_shift r p q
  refine ShortComplex.isoMk (Iso.refl _)
    (eqToIso (congrArg (T r) h))
    (eqToIso (congrArg (T r) ((congrArg (totalShift r) h).trans (shift_toTotal r (p,q)))))
    ?_ ?_
  · change (𝟙 _) ≫ ModuleCat.ofHom (pqD T d r (p - length r) (q - 1 + length r) p q) =
      d r (toTotal (centeredPrevious r p q)) ≫ eqToHom (congrArg (T r) h)
    rw [Category.id_comp, pqD_in]
    simp only [canonicalD, Category.assoc, eqToHom_trans]
  · change eqToHom (congrArg (T r) h) ≫
      ModuleCat.ofHom (pqD T d r p q (p + length r) (q + 1 - length r)) =
        d r (totalShift r (toTotal (centeredPrevious r p q))) ≫
          eqToHom (congrArg (T r) ((congrArg (totalShift r) h).trans (shift_toTotal r (p,q))))
    rw [pqD_out]
    unfold canonicalD
    rw [← eqToHom_naturality_assoc (d r) h, eqToHom_trans]

/-- Reindex a sequence expressed in filtration and total degree as a sequence
in the two first-quadrant bidegrees. -/
private abbrev pagesOfTotalDegree
    (outside : ∀ r p q, p < 0 ∨ q < 0 → Subsingleton (T r (toTotal (p,q))))
    (nextIso : ∀ r z, (totalShort T d sq r z).homology ≅ T (r+1) (totalShift r z)) :
    Pages.{0,u} k :=
  pagesOfHomology (pqTerm T) (pqD T d) (pqD_square T d sq) outside
    (fun r p q a b hab => by
      apply dite_eq_right
      intro hh
      apply hab.elim
      · intro h
        exact h (congrArg Prod.fst hh).symm
      · intro h
        exact h (congrArg Prod.snd hh).symm)
    (fun r p q =>
      ((ShortComplex.homologyFunctor _).mapIso (pqShortIso T d sq r p q)).symm ≪≫
        nextIso r (toTotal (centeredPrevious r p q)) ≪≫
        eqToIso (congrArg (T (r+1)) (toTotal_previous_shift r p q)))

open CategoryTheory.Limits
open AdvancedHomologicalAlgebra


section AbstractFiltered

variable {A : Type u} [Category A] [Abelian A]
variable {K : CochainComplex A ℤ} {F : Filtration K} (D : F03Specs.PageData F)

private abbrev filteredTerm (r : ℕ) (z : ℤ × ℤ) : A :=
  PageCohomology.object F D (length r) z.1 z.2

private def filteredDifferential (r : ℕ) (z : ℤ × ℤ) :
    filteredTerm D r z ⟶ filteredTerm D r (totalShift r z) :=
  D.differential (length r) (length_nonneg r) z.1 z.2

private theorem filteredSquare (r : ℕ) (z : ℤ × ℤ) :
    filteredDifferential D r z ≫ filteredDifferential D r (totalShift r z) = 0 := by
  obtain ⟨p,n⟩ := z
  exact D.square_zero (length r) (length_nonneg r) p n

private def filteredShort (r : ℕ) (z : ℤ × ℤ) : ShortComplex A :=
  ShortComplex.mk (filteredDifferential D r z) (filteredDifferential D r (totalShift r z))
    (filteredSquare D r z)

private def filteredNext (C : PageCohomology.Data F D) (r : ℕ) (z : ℤ × ℤ) :
    (filteredShort D r z).homology ≅ filteredTerm D (r+1) (totalShift r z) := by
  have hr : length r + 1 = length (r+1) := by unfold length; omega
  exact (C.nextIso (length r) (length_nonneg r) z.1 z.2).symm ≪≫
    eqToIso (congrArg (fun j => PageCohomology.object F D j (z.1 + length r) (z.2+1)) hr)

end AbstractFiltered

private theorem filteredOutside {K : CochainComplex (ModuleCat.{u} k) ℤ}
    {F : Filtration K} (D : F03Specs.PageData F)
    (outside : ∀ r p n : ℤ, 2 ≤ r → p < 0 ∨ n < p →
      IsZero (PageCohomology.object F D r p n))
    (r : ℕ) (p q : ℤ) (hpq : p < 0 ∨ q < 0) :
    Subsingleton ↥(show ModuleCat.{u} k from filteredTerm D r (toTotal (p,q))) :=
  ModuleCat.subsingleton_of_isZero
    (outside (length r) p (p+q) (by unfold length; omega) (hpq.imp id (by omega)))

/-- View the actual filtered pages, starting with page two, in filtration and
complementary degree. -/
abbrev filteredPages {K : CochainComplex (ModuleCat.{u} k) ℤ} {F : Filtration K}
    (D : F03Specs.PageData F) (C : PageCohomology.Data F D)
    (outside : ∀ r p n : ℤ, 2 ≤ r → p < 0 ∨ n < p →
      IsZero (PageCohomology.object F D r p n)) : Pages.{0,u} k :=
  pagesOfTotalDegree (filteredTerm D) (filteredDifferential D) (filteredSquare D)
    (filteredOutside D outside) (filteredNext D C)

section PathLimit

open JointGeometry.PathSerre.Specs (pathCochains FirstQuadrant Abutment)
open JointGeometry.Spectra.Specs (BasedCW)

variable {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
variable (D : F03Specs.PageData F) (C : PageCohomology.Data F D)

private abbrev pathPages (Q : FirstQuadrant D) : Pages.{0,u} F₂ :=
  filteredPages D C (fun r p n hr => Q r p n (by omega))

/-- The actual pages stabilize to zero outside the unit bidegree. -/
theorem pathPages_stable_zero (Q : FirstQuadrant D) (H : Abutment D)
    (p q : ℤ) (hn : p ≠ 0 ∨ q ≠ 0) :
    ∃ s : ℕ, ∀ r : ℕ, s ≤ r → Subsingleton ((pathPages D C Q).term r p q) := by
  obtain ⟨R, _, hR⟩ := H.stabilization (p+q)
  have hn' : p ≠ 0 ∨ p+q ≠ 0 := by omega
  refine ⟨R.toNat, fun r hr => ?_⟩
  obtain ⟨L⟩ := (hR (length r) (by unfold length; omega) p).1
  change Subsingleton ↥(show ModuleCat.{u} F₂ from PageCohomology.object F D (length r) p (p+q))
  exact ModuleCat.subsingleton_of_isZero ((H.zeroPieces p (p+q) hn').of_iso L.iso)

/-- At the origin, the limiting term on the actual side is the mod-two
scalar line supplied by the abutment. -/
theorem pathPages_stable_unit (Q : FirstQuadrant D) (H : Abutment D) :
    ∃ s : ℕ, ∀ r : ℕ, s ≤ r →
      Nonempty (((pathPages D C Q).term r 0 0) ≃ₗ[F₂] ULift.{u} F₂) := by
  obtain ⟨R, _, hR⟩ := H.stabilization 0
  refine ⟨R.toNat, fun r hr => ?_⟩
  obtain ⟨L⟩ := (hR (length r) (by unfold length; omega) 0).1
  obtain ⟨U⟩ := H.unitPiece
  change Nonempty (↥(show ModuleCat.{u} F₂ from PageCohomology.object F D (length r) 0 0) ≃ₗ[F₂] ULift.{u} F₂)
  exact ⟨(L.iso ≪≫ U).toLinearEquiv⟩

end PathLimit

end TotalDegreeComparison

section Origin

open JointGeometry.ComparisonPages (Pages length)

variable (E : Pages.{0,u} F₂)

/-- At the origin on any first-quadrant page of length at least two, every
element is a cycle and there are no nonzero boundaries. -/
def originSuccessor (r : ℕ) : E.term r 0 0 ≃ₗ[F₂] E.term (r+1) 0 0 := by
  have ho : ∀ x, E.outgoing r 0 0 x = 0 := by
    have h := E.zeroOutside r (0 + length r) (0 + 1 - length r)
      (Or.inr (by unfold length; omega))
    exact fun x => h.elim _ _
  have hi : ∀ x, E.incoming r 0 0 x = 0 := by
    have h := E.zeroOutside r (0 - length r) (0 - 1 + length r)
      (Or.inl (by unfold length; omega))
    intro x
    rw [h.elim x 0, map_zero]
  let l : E.term r 0 0 →ₗ[F₂] E.Cycles r 0 0 :=
    (LinearMap.id : E.term r 0 0 →ₗ[F₂] E.term r 0 0).codRestrict _
      (fun x => LinearMap.mem_ker.mpr (ho x))
  have hl : Function.Surjective l := fun y => ⟨y.val, Subtype.ext rfl⟩
  refine LinearEquiv.ofBijective ((E.next r 0 0).comp l) ⟨?_, ?_⟩
  · apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨y, hy⟩ := (E.next_eq_zero r 0 0 (l x)).mp hx
    exact hy.symm.trans (hi y)
  · exact (E.next_surjective r 0 0).comp hl

/-- The origin at page two is canonically identified with the origin on
each later page. -/
def originAt (r : ℕ) : E.term 0 0 0 ≃ₗ[F₂] E.term r 0 0 :=
  match r with
  | 0 => LinearEquiv.refl F₂ _
  | r+1 => (originAt r).trans (originSuccessor E r)

theorem originSuccessor_spec (r : ℕ) (a : E.term r 0 0) :
    ∃ z : E.Cycles r 0 0, z.val = a ∧ E.next r 0 0 z = originSuccessor E r a := by
  have h := E.zeroOutside r (0 + length r) (0 + 1 - length r)
    (Or.inr (by unfold length; omega))
  exact ⟨⟨a, LinearMap.mem_ker.mpr (h.elim _ _)⟩, rfl, rfl⟩

end Origin

/-- A cycle with prescribed inclusion and homology image.  Keeping the
short complex as a parameter lets us compare the two presentations before
elaborating their cycle and homology objects. -/
private def representsCycle {k : Type} [Field k] (S : ShortComplex (ModuleCat.{u} k))
    {A X Y : Type u} (f : S.homology → X) (a : A) (b : Y) : Prop :=
  ∃ v : S.cycles, HEq (S.iCycles v) a ∧ HEq (f (S.homologyπ v)) b

private theorem representsCycle_congr {k : Type} [Field k]
    (S : ShortComplex (ModuleCat.{u} k)) {A X Y B B' : Type u}
    (f : S.homology → X) (g : S.homology → Y) (a : A) (b : B) (b' : B')
    (h : ∀ x, HEq (g x) (f x)) (hb : HEq b b') :
    representsCycle S f a b ↔ representsCycle S g a b' := by
  unfold representsCycle
  constructor
  · rintro ⟨v, hv, hv'⟩
    exact ⟨v, hv, (h _).trans (hv'.trans hb)⟩
  · rintro ⟨v, hv, hv'⟩
    exact ⟨v, hv, (h _).symm.trans (hv'.trans hb.symm)⟩

section Adapter
variable {k : Type} [Field k]
variable (T : ℕ → ℤ × ℤ → ModuleCat.{u} k)
variable (d : ∀ r z, T r z ⟶ T r (totalShift r z))
variable (sq : ∀ r z, d r z ≫ d r (totalShift r z) = 0)
variable (outside : ∀ r p q, p < 0 ∨ q < 0 → Subsingleton (T r (toTotal (p,q))))
variable (nxt : ∀ r z, (totalShort T d sq r z).homology ≅ T (r+1) (totalShift r z))

private theorem eqToHom_apply_heq {R : Type} [Ring R] {V W : ModuleCat.{u} R}
    (h : V = W) (v : V) : HEq (eqToHom h v) v := by
  subst W
  rfl

/-- The additive differential is the original homogeneous differential,
with only the target grading coordinates changed. -/
private theorem pagesOfTotalDegree_outgoing (r : ℕ) (p q : ℤ)
    (a : (pagesOfTotalDegree T d sq outside nxt).term r p q) :
    HEq ((pagesOfTotalDegree T d sq outside nxt).outgoing r p q a)
      (d r (toTotal (p,q)) a) := by
  change HEq (ModuleCat.ofHom (pqD T d r p q (p+length r) (q+1-length r)) a) _
  rw [pqD_out]
  unfold canonicalD
  exact eqToHom_apply_heq _ _

/-- The cycles in predecessor coordinates identify with the kernel used
by the additive comparison. This identification preserves the class. -/
private theorem pagesOfTotalDegree_successor (r : ℕ) (p q : ℤ)
    (a : (pagesOfTotalDegree T d sq outside nxt).term r p q)
    (b : (pagesOfTotalDegree T d sq outside nxt).term (r+1) p q) :
    representsCycle (totalShort T d sq r (toTotal (centeredPrevious r p q)))
      (fun x => (nxt r (toTotal (centeredPrevious r p q))).hom x) a b ↔
    ∃ c : (pagesOfTotalDegree T d sq outside nxt).Cycles r p q,
      c.val = a ∧ (pagesOfTotalDegree T d sq outside nxt).next r p q c = b := by
  unfold representsCycle
  let S := totalShort T d sq r (toTotal (centeredPrevious r p q))
  let U := centered (pqTerm T) (pqD T d) (pqD_square T d sq) r p q
  let e : S ≅ U := pqShortIso T d sq r p q
  let ec := (ShortComplex.cyclesFunctor _).mapIso e ≪≫ U.moduleCatCyclesIso
  let A := pagesOfTotalDegree T d sq outside nxt
  have hc (v : S.cycles) : U.moduleCatCyclesIso.inv (ec.hom v) =
      ShortComplex.cyclesMap e.hom v := by
    exact Iso.hom_inv_id_apply U.moduleCatCyclesIso _
  have hval (v : S.cycles) : HEq ((ec.hom v : A.Cycles r p q).val) (S.iCycles v) := by
    have h₁ : U.iCycles (U.moduleCatCyclesIso.inv (ec.hom v)) = (ec.hom v : A.Cycles r p q).val :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom U.moduleCatCyclesIso_inv_iCycles) (ec.hom v)
    have h₂ : U.iCycles (ShortComplex.cyclesMap e.hom v) = e.hom.τ₂ (S.iCycles v) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.cyclesMap_i e.hom)) v
    exact (heq_of_eq (h₁.symm.trans ((congrArg U.iCycles (hc v)).trans h₂))).trans
      (eqToHom_apply_heq (congrArg (T r) (toTotal_previous_shift r p q)) _)
  have hnext (v : S.cycles) :
      HEq (A.next r p q (ec.hom v))
        ((nxt r (toTotal (centeredPrevious r p q))).hom (S.homologyπ v)) := by
    have hn : U.homologyπ (ShortComplex.cyclesMap e.hom v) =
        ((ShortComplex.homologyFunctor _).mapIso e).hom (S.homologyπ v) :=
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
        (ShortComplex.homologyπ_naturality e.hom)) v).symm
    let h := congrArg (T (r+1)) (toTotal_previous_shift r p q)
    change HEq (eqToHom h ((nxt r (toTotal (centeredPrevious r p q))).hom
      (((ShortComplex.homologyFunctor _).mapIso e).inv
        (U.homologyπ (U.moduleCatCyclesIso.inv (ec.hom v)))))) _
    rw [hc, hn]
    have hv := Iso.hom_inv_id_apply ((ShortComplex.homologyFunctor _).mapIso e)
      (show ((ShortComplex.homologyFunctor (ModuleCat k)).obj S : ModuleCat k) from S.homologyπ v)
    rw [hv]
    exact eqToHom_apply_heq h _
  constructor
  · rintro ⟨v, ha, hb⟩
    exact ⟨ec.hom v, eq_of_heq ((hval v).trans ha), eq_of_heq ((hnext v).trans hb)⟩
  · rintro ⟨c, ha, hb⟩
    let v := ec.inv c
    have hv : ec.hom v = c := Iso.inv_hom_id_apply ec c
    refine ⟨v, (hval v).symm.trans (heq_of_eq ?_), (hnext v).symm.trans (heq_of_eq ?_)⟩
    · rw [hv, ha]
    · rw [hv, hb]

end Adapter

section FilteredAdapter

open JointGeometry.TransgressivePageIdentification.Specs (PageSuccessor)
open JointGeometry.FilteredPages.Specs (object)
open AdvancedHomologicalAlgebra.MultiplicativePages (reindex_heq)

variable {k : Type} [Field k] {K : CochainComplex (ModuleCat.{u} k) ℤ} {F : Filtration K}
  (D : F03Specs.PageData F) (C : PageCohomology.Data F D)
  (outside : ∀ r p n : ℤ, 2 ≤ r → p < 0 ∨ n < p →
    IsZero (PageCohomology.object F D r p n))

private theorem filteredPages_outgoing (r : ℕ) (p q : ℤ)
    (a : (filteredPages D C outside).term r p q) :
    HEq ((filteredPages D C outside).outgoing r p q a)
      (D.differential (length r) (length_nonneg r) p (p+q) a) :=
  pagesOfTotalDegree_outgoing (filteredTerm D) (filteredDifferential D)
    (filteredSquare D) (filteredOutside D outside) (filteredNext D C) r p q a

private theorem pageSuccessor_iff_at (j : ℤ) (hj : 0 ≤ j)
    (p n s m : ℤ) (hs : s = p-j) (hm : m = n-1)
    (a : object D j p n) (b : object D (j+1) p n) :
    PageSuccessor C j p n hj a b ↔
      representsCycle (PageCohomology.shortComplex F D j hj s m)
        (fun x => (C.nextIso j hj s m).inv x) a b := by
  unfold representsCycle
  subst s
  subst m
  constructor
  · rintro ⟨v, ha, hb⟩
    exact ⟨v, (heq_of_eq ha).trans (reindex_heq _ _ _ _),
      (heq_of_eq hb).trans (reindex_heq _ _ _ _)⟩
  · rintro ⟨v, ha, hb⟩
    exact ⟨v, eq_of_heq (ha.trans (reindex_heq _ _ _ _).symm),
      eq_of_heq (hb.trans (reindex_heq _ _ _ _).symm)⟩

set_option maxHeartbeats 6500000 in
private theorem filteredPages_successor (r : ℕ) (p q : ℤ)
    (a : (filteredPages D C outside).term r p q)
    (b : (filteredPages D C outside).term (r+1) p q) :
    let b' := (eqToHom (congrArg (fun t => object D t p (p+q))
      (show length (r+1) = length r + 1 by unfold length; omega))) b
    PageSuccessor C (length r) p (p+q) (length_nonneg r) a b' ↔
      ∃ c : (filteredPages D C outside).Cycles r p q,
        c.val = a ∧ (filteredPages D C outside).next r p q c = b := by
  intro b'
  let z := toTotal (centeredPrevious r p q)
  have h₁ : z.1 = p - length r := rfl
  have h₂ : z.2 = (p+q) - 1 := by dsimp [z, toTotal, centeredPrevious]; omega
  let a' : object D (length r) p (p+q) := a
  refine (pageSuccessor_iff_at D C (length r) (length_nonneg r) p (p+q) z.1 z.2 h₁ h₂ a' b').trans
    (Iff.trans ?_ (pagesOfTotalDegree_successor (filteredTerm D) (filteredDifferential D)
      (filteredSquare D) (filteredOutside D outside) (filteredNext D C) r p q a b))
  let S := PageCohomology.shortComplex F D (length r) (length_nonneg r) z.1 z.2
  have hlen : length (r+1) = length r + 1 := by unfold length; omega
  have hb : HEq b' b :=
    eqToHom_apply_heq (congrArg (fun t => object D t p (p+q)) hlen) b
  let f (x : S.homology) := (C.nextIso (length r) (length_nonneg r) z.1 z.2).inv x
  let g (x : S.homology) := (filteredNext D C r z).hom x
  have hg (x : S.homology) : HEq (g x) (f x) :=
    eqToHom_apply_heq (congrArg (fun t => object D t (z.1+length r) (z.2+1)) hlen.symm) (f x)
  exact representsCycle_congr S f g a b' b hg hb


end FilteredAdapter


section NormalizedPageProducts

open CategoryTheory AdvancedHomologicalAlgebra
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.PathSerre.Specs (pathCochains SuccessiveProducts)
open JointGeometry.FilteredPages.Specs (FilteredPairing PagePairing object)
open JointGeometry.TransgressivePageIdentification.Specs (PageSuccessor)
open AdvancedHomologicalAlgebra.MultiplicativePages (reindex reindex_heq)


variable {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
  {D : F03Specs.PageData F} {P : FilteredPairing F F F}
  (C : PageCohomology.Data F D) (M : PagePairing P D D D)

private theorem two_reindices_mul (r : ℤ) (hr : 0 ≤ r)
    {p p' k k' s s' l l' : ℤ}
    (e₁ : p = p') (e₂ : k = k') (e₃ : s = s') (e₄ : l = l')
    (x : object D r p k) (y : object D r s l) :
    HEq (M.mul r hr p' k' s' l'
      (reindex (object D r) e₁ e₂ x) (reindex (object D r) e₃ e₄ y))
      (M.mul r hr p k s l x y) := by
  subst p'; subst k'; subst s'; subst l'
  rfl

/-- A witness of the successor relation in predecessor coordinates. -/
private theorem pageSuccessor_at (r : ℤ) (hr : 0 ≤ r) (p n q m : ℤ)
    (hp : q = p+r) (hn : m = n+1)
    (a : object D r q m) (b : object D (r+1) q m)
    (x : (PageCohomology.shortComplex F D r hr p n).cycles)
    (ha : HEq ((PageCohomology.shortComplex F D r hr p n).iCycles x) a)
    (hb : HEq ((C.nextIso r hr p n).inv
      ((PageCohomology.shortComplex F D r hr p n).homologyπ x)) b) :
    PageSuccessor C r q m hr a b := by
  have he : q-r = p := by omega
  have hf : m-1 = n := by omega
  subst p; subst n
  exact ⟨x, eq_of_heq (ha.trans (reindex_heq _ _ _ _).symm),
    eq_of_heq (hb.trans (reindex_heq _ _ _ _).symm)⟩

/-- Page multiplication preserves the relation between a cycle and its
next-page class. -/
theorem pageSuccessor_mul (S : SuccessiveProducts D C P M) (r : ℤ) (hr : 1 ≤ r)
    (p k s l : ℤ) (a : object D r p k) (a' : object D (r+1) p k)
    (b : object D r s l) (b' : object D (r+1) s l)
    (ha : PageSuccessor C r p k (by omega) a a')
    (hb : PageSuccessor C r s l (by omega) b b') :
    PageSuccessor C r (p+s) (k+l) (by omega)
      (M.mul r (by omega) p k s l a b) (M.mul (r+1) (by omega) p k s l a' b') := by
  obtain ⟨x,hx,hx'⟩ := ha
  obtain ⟨y,hy,hy'⟩ := hb
  obtain ⟨z, hz,hz'⟩ := S.compatible r hr (p-r) (k-1) (s-r) (l-1) x y
  refine pageSuccessor_at C r (by omega) _ _ _ _ (by omega) (by omega) _ _ z ?_ ?_
  · refine hz.trans ?_
    rw [hx,hy]
    exact two_reindices_mul M r (by omega) _ _ _ _ _ _
  · refine (heq_of_eq hz').trans ((reindex_heq _ _ _ _).trans ?_)
    rw [hx',hy']
    exact two_reindices_mul M (r+1) (by omega) _ _ _ _ _ _


variable {C}

theorem differential_eq_zero_of_pageSuccessor {r p n : ℤ} (hr : 0 ≤ r)
    {a : object D r p n} {b : object D (r+1) p n}
    (h : PageSuccessor C r p n hr a b) : D.differential r hr p n a = 0 := by
  obtain ⟨x,hx,-⟩ := h
  let S := PageCohomology.shortComplex F D r hr (p-r) (n-1)
  have he : S.g (S.iCycles x) = 0 :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.iCycles_g) x
  have hf : HEq (S.g (S.iCycles x)) (D.differential r hr p n a) := by
    rw [hx]
    let d' := fun p n => D.differential r hr p n
    have htransport : ∀ p' n' (hp : p = p') (hn : n = n'),
        HEq (d' p' n' (reindex (object D r) hp hn a)) (d' p n a) := by
      intro p' n' hp hn
      subst p'; subst n'
      rfl
    exact htransport _ _ (by omega) (by omega)
  have hz : HEq (0 : S.X₃) (0 : object D r (p+r) (n+1)) := by
    let m := fun p n => (0 : object D r p n)
    have hzero : ∀ {p n p' n' : ℤ}, p = p' → n = n' → HEq (m p n) (m p' n') := by
      intro p n p' n' hp hn
      subst p'; subst n'
      rfl
    exact hzero (by omega) (by omega)
  exact eq_of_heq (hf.symm.trans ((heq_of_eq he).trans hz))

end NormalizedPageProducts

section GradedProducts

variable {A : (ℤ × ℤ) → ModuleCat.{u} F₂}

private abbrev gradedTotal (A : (ℤ × ℤ) → ModuleCat.{u} F₂) := ⨁ i, ↥(A i)

variable (m : ∀ i j, A i →ₗ[F₂] A j →ₗ[F₂] A (i+j))

private theorem gradedTotal_of_heq {i j : ℤ × ℤ} (h : i = j)
    {a : A i} {b : A j} (hab : HEq a b) :
    DirectSum.of (fun i => ↥(A i)) i a = DirectSum.of (fun i => ↥(A i)) j b :=
  DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext h hab)

private theorem gradedTotal_mul_of {i j : ℤ × ℤ} (a : A i) (b : A j) :
    letI := grading (A := A) m
    DirectSum.of (fun i => ↥(A i)) i a * DirectSum.of (fun i => ↥(A i)) j b =
      DirectSum.of (fun i => ↥(A i)) (i+j) (m i j a b) :=
  letI := grading (A := A) m
  DirectSum.of_mul_of (A := fun i => ↥(A i)) a b

private theorem gradedTotal_mul_assoc
    (hm : ∀ i j k (a : A i) (b : A j) (c : A k),
      HEq (m (i+j) k (m i j a b) c) (m i (j+k) a (m j k b c)))
    (a b c : gradedTotal A) :
    letI := grading (A := A) m
    (a * b) * c = a * (b * c) := by
  let _ := grading (A := A) m
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' h h' => simp only [add_mul, h, h']
  | of i a =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' h h' => simp only [mul_add, add_mul, h, h']
    | of j b =>
      induction c using DirectSum.induction_on with
      | zero => simp
      | add c c' h h' => simp only [mul_add, h, h']
      | of k c =>
        simp only [gradedTotal_mul_of m]
        exact gradedTotal_of_heq (add_assoc i j k) (hm i j k a b c)

private theorem gradedTotal_mul_comm
    (hm : ∀ i j (a : A i) (b : A j), HEq (m i j a b) (m j i b a))
    (a b : gradedTotal A) :
    letI := grading (A := A) m
    a * b = b * a := by
  let _ := grading (A := A) m
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' h h' => simp only [add_mul, mul_add, h, h']
  | of i a =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' h h' => simp only [add_mul, mul_add, h, h']
    | of j b =>
      simp only [gradedTotal_mul_of m]
      exact gradedTotal_of_heq (add_comm i j) (hm i j a b)

variable {δ : ℤ × ℤ} (d : ∀ i, A i →ₗ[F₂] A (i+δ))

/-- The total linear map of a family of homogeneous degree-shifting maps. -/
private def gradedTotalDifferential : gradedTotal A →ₗ[F₂] gradedTotal A :=
  DirectSum.toModule F₂ _ _ fun i => (DirectSum.lof F₂ _ _ (i+δ)).comp (d i)

private theorem gradedTotalDifferential_of (i : ℤ × ℤ) (a : A i) :
    gradedTotalDifferential d (DirectSum.of (fun i => ↥(A i)) i a) =
      DirectSum.of (fun i => ↥(A i)) (i+δ) (d i a) := by
  change (DirectSum.toModule F₂ (ℤ × ℤ) (gradedTotal A)
    (fun i => (DirectSum.lof F₂ _ _ (i+δ)).comp (d i)))
      (DirectSum.lof F₂ (ℤ × ℤ) (fun i => ↥(A i)) i a) = _
  rw [DirectSum.toModule_lof]
  rfl

/-- A homogeneous Leibniz rule in the direct sum extends to arbitrary
finite sums of homogeneous terms. -/
private theorem gradedTotal_leibniz
    (hd : ∀ i j (a : A i) (b : A j),
      DirectSum.of (fun i => ↥(A i)) ((i+j)+δ) (d (i+j) (m i j a b)) =
        DirectSum.of (fun i => ↥(A i)) ((i+δ)+j) (m (i+δ) j (d i a) b) +
          DirectSum.of (fun i => ↥(A i)) (i+(j+δ)) (m i (j+δ) a (d j b)))
    (a b : gradedTotal A) :
    letI := grading (A := A) m
    gradedTotalDifferential d (a*b) =
      gradedTotalDifferential d a * b + a * gradedTotalDifferential d b := by
  let _ := grading (A := A) m
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' h h' => simp only [map_add, add_mul, h, h', add_add_add_comm]
  | of i a =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' h h' => simp only [map_add, mul_add, h, h', add_add_add_comm]
    | of j b => simpa only [gradedTotal_mul_of m, gradedTotalDifferential_of] using hd i j a b

end GradedProducts

section FilteredAlgebra

open JointGeometry.FilteredPages.Specs (FilteredPairing PagePairing object)
open AdvancedHomologicalAlgebra.MultiplicativePages (reindex sign)

variable {K : CochainComplex (ModuleCat.{u} F₂) ℤ} {F : Filtration K}
    {D : F03Specs.PageData F} {P : FilteredPairing F F F}
    (M : PagePairing P D D D)

private theorem totalMul_homogeneous (r : ℕ) (i j : ℤ × ℤ)
    (a : Component D r i) (b : Component D r j) :
    totalMul M r (includeGrade D r i a) (includeGrade D r j b) =
      includeGrade D r (i+j) (homogeneousMul M r i j a b) :=
  gradedTotal_mul_of (A := Component D r) (homogeneousMul M r) a b

private theorem totalDifferential_homogeneous (r : ℕ) (i : ℤ × ℤ) (a : Component D r i) :
    totalDifferential D r (includeGrade D r i a) =
      includeGrade D r (i + (length r,1)) (homogeneousDifferential D r i a) :=
  gradedTotalDifferential_of (A := Component D r) (homogeneousDifferential D r) i a

private theorem includeGrade_reindex (r : ℕ) (i j : ℤ × ℤ) (h : i = j)
    (x : Component D r i) :
    includeGrade D r j
      (reindex (object D (length r)) (congrArg Prod.fst h) (congrArg Prod.snd h) x) =
      includeGrade D r i x := by
  subst j
  rfl

set_option maxHeartbeats 4000000 in
private theorem total_leibniz (r : ℕ) (a b : Total D r) :
    totalDifferential D r (totalMul M r a b) =
      totalMul M r (totalDifferential D r a) b + totalMul M r a (totalDifferential D r b) := by
  refine gradedTotal_leibniz (A := Component D r) (homogeneousMul M r)
    (homogeneousDifferential D r) ?_ a b
  intro i j x y
  let δ := (length r, (1 : ℤ))
  let m := homogeneousMul M r
  let d := homogeneousDifferential D r
  change includeGrade D r ((i+j)+δ)
      (D.differential (length r) (length_nonneg r) (i.1+j.1) (i.2+j.2) (m i j x y)) =
    includeGrade D r ((i+δ)+j) (m (i+δ) j (d i x) y) +
      includeGrade D r (i+(j+δ)) (m i (j+δ) x (d j y))
  have hs : sign (R := F₂) i.2 = 1 := by
    unfold sign
    rw [show (-1 : F₂) = 1 from ZMod.neg_eq_self_mod_two 1, one_pow]
  have h := M.leibniz (length r) (length_nonneg r) i.1 i.2 j.1 j.2 x y
  rw [hs, one_smul] at h
  refine (congrArg (includeGrade D r ((i+j)+δ)) h).trans ?_
  let h₁ : (i+δ)+j = (i+j)+δ :=
    (add_assoc i δ j).trans ((congrArg (i + ·) (add_comm δ j)).trans (add_assoc i j δ).symm)
  let h₂ : i+(j+δ) = (i+j)+δ := (add_assoc i j δ).symm
  let transport := @includeGrade_reindex K F D r
  have e₁ := transport ((i+δ)+j) ((i+j)+δ) h₁ (m (i+δ) j (d i x) y)
  have e₂ := transport (i+(j+δ)) ((i+j)+δ) h₂ (m i (j+δ) x (d j y))
  exact (map_add (includeGrade D r ((i+j)+δ)) _ _).trans
    (congrArg₂ (fun x y : Total D r => x + y) e₁ e₂)

end FilteredAlgebra

section ActualAlgebra

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.PathLayers.Specs (fiber)
open JointGeometry.Homology.Specs (cup)
open JointGeometry.PathSerre.Specs (pathCochains SecondPage PageAlgebra SuccessiveProducts)
open JointGeometry.FilteredPages.Specs (FilteredPairing PagePairing object)
open JointGeometry.TransgressiveBasis.Specs (Grade)
open AdvancedHomologicalAlgebra.MultiplicativePages (reindex_heq)

variable {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} {P : FilteredPairing F F F}
    (M : PagePairing P D D D)

set_option maxHeartbeats 1700000 in
private theorem initial_mul (E : SecondPage D P M)
    (p q s t : ℕ) (a : Grade B.space p) (b : Grade (fiber B) q)
    (c : Grade B.space s) (d : Grade (fiber B) t) :
    totalMul M 0 (secondPageTotal E p q (a ⊗ₜ[F₂] b)) (secondPageTotal E s t (c ⊗ₜ[F₂] d)) =
      secondPageTotal E (p+s) (q+t)
        (cup F₂ B.space p s a c ⊗ₜ[F₂] cup F₂ (fiber B) q t b d) := by
  let i : ℤ × ℤ := (p, ((p+q : ℕ) : ℤ))
  let j : ℤ × ℤ := (s, ((s+t : ℕ) : ℤ))
  let k : ℤ × ℤ := (↑(p+s : ℕ), ↑((p+s)+(q+t) : ℕ))
  let x : Component D 0 i := E.iso p q (a ⊗ₜ[F₂] b)
  let y : Component D 0 j := E.iso s t (c ⊗ₜ[F₂] d)
  let z : Component D 0 k := E.iso (p+s) (q+t)
    (cup F₂ B.space p s a c ⊗ₜ[F₂] cup F₂ (fiber B) q t b d)
  change totalMul M 0 (includeGrade D 0 i x) (includeGrade D 0 j y) = includeGrade D 0 k z
  refine (totalMul_homogeneous M 0 i j x y).trans ?_
  have h : i+j = k := by
    apply Prod.ext <;> dsimp [i,j,k] <;> omega
  refine (includeGrade_reindex (D := D) 0 (i+j) k h (homogeneousMul M 0 i j x y)).symm.trans ?_
  exact congrArg (includeGrade D 0 k) (E.product p q s t a b c d)

set_option maxHeartbeats 4500000 in
private theorem pageLaws (C : PageCohomology.Data F D) (E : SecondPage D P M)
    (S : SuccessiveProducts D C P M) (H : PageAlgebra D P M) : Laws C M E := by
  constructor
  · exact totalMul_homogeneous M
  · exact totalDifferential_homogeneous (D := D)
  · intro r a b
    have hr : 2 ≤ length r := by unfold length; omega
    exact gradedTotal_mul_comm (A := Component D r) (homogeneousMul M r)
      (fun i j x y => (H (length r) hr).2 i.1 i.2 j.1 j.2 x y) a b
  · intro r a b c
    have hr : 2 ≤ length r := by unfold length; omega
    exact gradedTotal_mul_assoc (A := Component D r) (homogeneousMul M r)
      (fun i j k x y z => (H (length r) hr).1 i.1 i.2 j.1 j.2 k.1 k.2 x y z) a b c
  · intro r a b c
    letI := grading (A := Component D r) (homogeneousMul M r)
    change (a+b) * c = a*c + b*c
    exact add_mul a b c
  · intro r a b c
    letI := grading (A := Component D r) (homogeneousMul M r)
    change a * (b+c) = a*b + a*c
    exact mul_add a b c
  · exact total_leibniz M
  · intro r p n hr a a' h
    exact differential_eq_zero_of_pageSuccessor (D := D) (C := C) hr h
  · exact pageSuccessor_mul C M S
  · exact initial_mul M E

end ActualAlgebra

section ActualAdapter

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.PathSerre.Specs (pathCochains FirstQuadrant Abutment)

variable {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
  (D : F03Specs.PageData F) (C : PageCohomology.Data F D)

/-- The additive adapter of the actual cochain spectral sequence. -/
def pathAdapter (Q : FirstQuadrant D) (H : Abutment D) : Specs.Adapter D C where
  pages := pathPages D C Q
  component _ _ _ := LinearEquiv.refl F₂ _
  outgoing := filteredPages_outgoing D C _
  successor := filteredPages_successor D C _
  originSuccessor := originSuccessor (pathPages D C Q)
  origin_next := originSuccessor_spec (pathPages D C Q)
  stable_zero := pathPages_stable_zero D C Q H
  stable_unit := pathPages_stable_unit D C Q H

end ActualAdapter

/-- The adapter and page laws are constructed from the supplied actual page
data and the product, support and convergence properties of those pages. -/
theorem actualPages_conditional : Specs.Expected.actualPages.{u} := by
  intro B F D C P M E Q S H U
  exact ⟨⟨pathAdapter D C Q U, pageLaws M C E S H⟩⟩

end JointGeometry.TransgressiveActualPages

universe v8_closure_b2f1dcd9c291b753_u0
theorem _root_.«JointGeometry».«TransgressiveActualPages».«actualPages» : _root_.«JointGeometry».«TransgressiveActualPages».«Specs».«Expected».«actualPages».{v8_closure_b2f1dcd9c291b753_u0} :=
  @_root_.«JointGeometry».«TransgressiveActualPages».«actualPages_conditional».{v8_closure_b2f1dcd9c291b753_u0}
