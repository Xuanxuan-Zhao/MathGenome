import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialRectangleChains
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial

universe u v w

namespace KTheoryFoundations.BisimplicialRectangleChains

open BisimplicialRectangleChainsSpec (collapse rawChains rectangle)
open TopologyModelSpec (bisimplicialDiagonal BisimplicialSet)
open TopologyBisimplicialSpec (rows)
open SimplicialObject.Augmented (ExtraDegeneracy)

section Chains

variable {V : Type v} [Category.{w} V] [Abelian V]

abbrev rawDiagonal (L : Type u ⥤ V) := BisimplicialRectangleChainsSpec.rawDiagonal L
abbrev rawDouble (L : Type u ⥤ V) := BisimplicialRectangleChainsSpec.rawDouble L
abbrev rawTotal [HasFiniteCoproducts V] (L : Type u ⥤ V) :=
  BisimplicialRectangleChainsSpec.rawTotal L
abbrev diagonalAugmentation (L : Type u ⥤ V) (X : BisimplicialSet.{u}) :=
  BisimplicialRectangleChainsSpec.diagonalAugmentation L X
abbrev totalAugmentation [HasFiniteCoproducts V] (L : Type u ⥤ V) (X : BisimplicialSet.{u}) :=
  BisimplicialRectangleChainsSpec.totalAugmentation L X

end Chains

local notation "down" => ComplexShape.down ℕ

set_option backward.isDefEq.respectTransparency false in
private def standardExtra (a : SimplexCategory) :
    ExtraDegeneracy (collapse (SSet.stdSimplex.{u}.obj a)) :=
  (SSet.Augmented.StandardSimplex.extraDegeneracy a).ofIso
    (Comma.isoMk (X := SSet.Augmented.stdSimplex.obj a)
      (Y := collapse (SSet.stdSimplex.obj a)) (Iso.refl _) (terminalIsTerminal.uniqueUpToIso Types.isTerminalPUnit)
      (by ext n x; rfl))

/-- The two coordinates of a simplex in the lifted representable. -/
private def rectangleEquiv (j : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ)
    (p q : SimplexCategoryᵒᵖ) :
    (rectangle.{u} j).obj (p, q) ≃
      (SSet.stdSimplex.{u}.obj j.1.unop).obj p × (SSet.stdSimplex.{u}.obj j.2.unop).obj q where
  toFun x := (ULift.up x.down.1.unop, ULift.up x.down.2.unop)
  invFun x := ULift.up (x.1.down.op, x.2.down.op)
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

private abbrev diagRectangle (j : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) :=
  collapse (bisimplicialDiagonal.obj (rectangle.{u} j))

private def diagonalExtra (j : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) :
    ExtraDegeneracy (diagRectangle.{u} j) where
  s' := ↾fun x => (rectangleEquiv j _ _).symm
    ((standardExtra j.1.unop).s' x, (standardExtra j.2.unop).s' x)
  s n := ↾fun x =>
    let a := rectangleEquiv j (op ⦋n⦌) (op ⦋n⦌) x
    (rectangleEquiv j _ _).symm
      ((standardExtra j.1.unop).s n a.1, (standardExtra j.2.unop).s n a.2)
  s'_comp_ε := by ext x; change PUnit.unit = x; cases x; rfl
  s₀_comp_δ₁ := by
    ext x
    apply (rectangleEquiv j (op ⦋0⦌) (op ⦋0⦌)).injective
    apply Prod.ext
    · exact congrArg (fun f => f ((rectangleEquiv j _ _ x).1))
        (standardExtra j.1.unop).s₀_comp_δ₁
    · exact congrArg (fun f => f ((rectangleEquiv j _ _ x).2))
        (standardExtra j.2.unop).s₀_comp_δ₁
  s_comp_δ₀ n := by
    ext x
    apply (rectangleEquiv j (op ⦋n⦌) (op ⦋n⦌)).injective
    apply Prod.ext
    · exact congrArg (fun f => f ((rectangleEquiv j _ _ x).1))
        ((standardExtra j.1.unop).s_comp_δ₀ n)
    · exact congrArg (fun f => f ((rectangleEquiv j _ _ x).2))
        ((standardExtra j.2.unop).s_comp_δ₀ n)
  s_comp_δ n i := by
    ext x
    apply (rectangleEquiv j (op ⦋n + 1⦌) (op ⦋n + 1⦌)).injective
    apply Prod.ext
    · exact congrArg (fun f => f ((rectangleEquiv j _ _ x).1))
        ((standardExtra j.1.unop).s_comp_δ n i)
    · exact congrArg (fun f => f ((rectangleEquiv j _ _ x).2))
        ((standardExtra j.2.unop).s_comp_δ n i)
  s_comp_σ n i := by
    ext x
    apply (rectangleEquiv j (op ⦋n + 2⦌) (op ⦋n + 2⦌)).injective
    apply Prod.ext
    · exact congrArg (fun f => f ((rectangleEquiv j _ _ x).1))
        ((standardExtra j.1.unop).s_comp_σ n i)
    · exact congrArg (fun f => f ((rectangleEquiv j _ _ x).2))
        ((standardExtra j.2.unop).s_comp_σ n i)

/-- Contract both coordinates of a diagonal rectangle by prefixing their first vertices. -/
theorem diagonalContraction : BisimplicialRectangleChainsSpec.diagonalContraction.{u,v,w} := by
  intro V _ _ _ L j
  exact ⟨((diagonalExtra j).map L).homotopyEquiv, rfl⟩

private def augmentedRows (j : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) :
    SimplicialObject.Augmented SSet.{u} where
  left := rows.obj (rectangle.{u} j)
  right := SSet.stdSimplex.obj j.2.unop
  hom :=
    { app := fun p => { app := fun q => ↾fun x => (rectangleEquiv j p q x).2 }
      naturality := by
        intro p p' f
        ext q x
        change ULift.up ((x.down.2 ≫ 𝟙 q).unop) = ULift.up (x.down.2.unop)
        rw [Category.comp_id] }

set_option backward.isDefEq.respectTransparency false in
private def rowsExtra (j : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) :
    ExtraDegeneracy (augmentedRows.{u} j) where
  s' :=
    { app := fun q => ↾fun x => (rectangleEquiv j _ q).symm
          ((standardExtra j.1.unop).s' PUnit.unit, x) }
  s n :=
    { app := fun q => ↾fun x =>
        let a := rectangleEquiv j (op ⦋n⦌) q x
        (rectangleEquiv j _ q).symm ((standardExtra j.1.unop).s n a.1, a.2) }
  s'_comp_ε := by ext q x; rfl
  s₀_comp_δ₁ := by
    ext q x
    apply (rectangleEquiv j (op ⦋0⦌) q).injective
    apply Prod.ext
    · have h := congrArg (fun f => f ((rectangleEquiv j _ q x).1))
        (standardExtra j.1.unop).s₀_comp_δ₁
      exact h
    · change ULift.up ((x.down.2 ≫ 𝟙 q).unop) = ULift.up x.down.2.unop
      rw [Category.comp_id]
  s_comp_δ₀ n := by
    ext q x
    apply (rectangleEquiv j (op ⦋n⦌) q).injective
    apply Prod.ext
    · exact congrArg (fun f => f ((rectangleEquiv j _ q x).1))
        ((standardExtra j.1.unop).s_comp_δ₀ n)
    · change ULift.up ((x.down.2 ≫ 𝟙 q).unop) = ULift.up x.down.2.unop
      simp only [Category.comp_id]
  s_comp_δ n i := by
    ext q x
    apply (rectangleEquiv j (op ⦋n + 1⦌) q).injective
    apply Prod.ext
    · exact congrArg (fun f => f ((rectangleEquiv j _ q x).1))
        ((standardExtra j.1.unop).s_comp_δ n i)
    · rfl
  s_comp_σ n i := by
    ext q x
    apply (rectangleEquiv j (op ⦋n + 2⦌) q).injective
    apply Prod.ext
    · exact congrArg (fun f => f ((rectangleEquiv j _ q x).1))
        ((standardExtra j.1.unop).s_comp_σ n i)
    · rfl

section TotalHomotopy

variable {V : Type v} [Category.{w} V] [Abelian V] [HasFiniteCoproducts V]

open BisimplicialRectangleChainsSpec (firstQuadrantHasTotal)
open HomologicalComplex₂ Preadditive

@[simp]
private lemma horizontalZero (K : HomologicalComplex₂ V down down) (q n : ℕ) : K.d₁ down 0 q n = 0 :=
  K.d₁_eq_zero down 0 q n (by decide)

@[simp]
private lemma verticalZero (K : HomologicalComplex₂ V down down) (p n : ℕ) : K.d₂ down p 0 n = 0 :=
  K.d₂_eq_zero down p 0 n (by decide)

@[simp]
private lemma horizontalSucc (K : HomologicalComplex₂ V down down) (p q n : ℕ) (h : p + q = n) :
    K.d₁ down (p + 1) q n = (K.d (p + 1) p).f q ≫ K.ιTotal down p q n h := by
  rw [K.d₁_eq down (show (down).Rel (p + 1) p from rfl) q n h]
  exact one_smul _ _

@[simp]
private lemma verticalSucc (K : HomologicalComplex₂ V down down) (p q n : ℕ) (h : p + q = n) :
    K.d₂ down p (q + 1) n =
      (-1 : ℤ) ^ p • ((K.X p).d (q + 1) q ≫ K.ιTotal down p q n h) := by
  rw [K.d₂_eq down p (show (down).Rel (q + 1) q from rfl) n h]
  change ((-1 : ℤˣ) ^ p) • _ = _
  rw [Units.smul_def, Units.val_pow_eq_pow_val]
  rfl

variable {K M : HomologicalComplex₂ V down down} {f g : K ⟶ M}

private def horizontalStep (h : Homotopy f g) (n : ℕ) :
    (K.total down).X n ⟶ (M.total down).X (n + 1) :=
  K.totalDesc fun p q hpq =>
    (h.hom p (p + 1)).f q ≫ M.ιTotal down (p + 1) q (n + 1) (by
      change p + q = n at hpq
      change (p + 1) + q = n + 1
      omega)

@[reassoc (attr := simp)]
private lemma ι_horizontalStep (h : Homotopy f g) (p q n : ℕ) (hpq : p + q = n) :
    K.ιTotal down p q n hpq ≫ horizontalStep h n =
      (h.hom p (p + 1)).f q ≫ M.ιTotal down (p + 1) q (n + 1) (by
        change (p + 1) + q = n + 1
        omega) :=
  K.ι_totalDesc _ _ _ _

@[reassoc]
private lemma ι_total_d (K : HomologicalComplex₂ V down down) (p q n m : ℕ) (hpq : p + q = n) :
    K.ιTotal down p q n hpq ≫ (K.total down).d n m =
      K.d₁ down p q m + K.d₂ down p q m := by
  rw [total_d, comp_add, ι_D₁, ι_D₂]

set_option backward.isDefEq.respectTransparency false in
/-- A homotopy of bicomplex maps in the outer chain direction induces a
homotopy of their signed sum total maps. -/
def totalHorizontalHomotopy (h : Homotopy f g) :
    Homotopy (total.map f down) (total.map g down) where
  hom n m := if hnm : n + 1 = m then horizontalStep h n ≫ eqToHom (congrArg _ hnm) else 0
  zero n m hnm := dite_eq_right hnm
  comm n := by
    have step (j : ℕ) :
        (if hnm : j + 1 = j + 1 then
          horizontalStep h j ≫ eqToHom (congrArg (M.total down).X hnm) else 0) =
        horizontalStep h j := by simp
    have outer (p q : ℕ) := congrArg (fun a => HomologicalComplex.Hom.f a q) (h.comm p)
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, step]
      apply total.hom_ext down
      intro p q hpq
      change p + q = 0 at hpq
      obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hpq
      simp only [zero_add, ιTotal_map, comp_add, ι_horizontalStep_assoc, ι_total_d,
        horizontalSucc, verticalZero, add_zero]
      have eq := outer 0 0
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at eq
      simpa only [zero_add, HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
        Category.assoc, add_comp] using congrArg (fun a => a ≫ M.ιTotal down 0 0 0 rfl) eq
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, step, step]
      apply total.hom_ext down
      intro p q hpq
      change p + q = n + 1 at hpq
      cases p with
      | zero =>
        obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨n, by omega⟩
        have eq := outer 0 (q + 1)
        rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at eq
        simp only [zero_add, HomologicalComplex.add_f_apply, HomologicalComplex.comp_f] at eq
        simp (disch := omega) only [ιTotal_map, comp_add, ι_total_d_assoc,
          ι_horizontalStep_assoc, ι_horizontalStep, ι_total_d, horizontalZero, verticalSucc, horizontalSucc, pow_zero, pow_one, one_smul,
          zero_add, Category.assoc, neg_smul, comp_neg]
        rw [← HomologicalComplex.Hom.comm_assoc, eq, add_comp, Category.assoc]
        abel
      | succ p =>
        have eq := outer (p + 1) q
        rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at eq
        simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f] at eq
        cases q with
        | zero =>
          simp (disch := omega) only [ιTotal_map, comp_add, ι_total_d_assoc,
            ι_horizontalStep_assoc, ι_horizontalStep, ι_total_d, verticalZero, horizontalSucc, add_zero, Category.assoc]
          rw [eq]
          simp only [add_comp, Category.assoc]
        | succ q =>
          simp (disch := omega) only [ιTotal_map, comp_add, add_comp, ι_total_d_assoc,
            ι_horizontalStep_assoc, ι_horizontalStep, ι_total_d, horizontalSucc, verticalSucc, Category.assoc, comp_zsmul, zsmul_comp,
            pow_succ, mul_neg, mul_one, neg_smul, neg_comp, neg_neg]
          rw [← HomologicalComplex.Hom.comm_assoc, eq]
          simp only [add_comp, Category.assoc]
          abel

end TotalHomotopy

variable {V : Type v} [Category.{w} V] [Abelian V] [HasFiniteCoproducts V]

open HomologicalComplex₂

private abbrev outerSingle (A : ChainComplex V ℕ) :
    HomologicalComplex₂ V down down :=
  (ChainComplex.single₀ (ChainComplex V ℕ)).obj A

private def outerSingleProjection (A : ChainComplex V ℕ) (n : ℕ) :
    ((outerSingle A).total down).X n ⟶ A.X n :=
  (outerSingle A).totalDesc fun p q hpq => by
    change p + q = n at hpq
    by_cases hp : p = 0
    · subst p
      obtain rfl : q = n := by omega
      exact 𝟙 _
    · exact 0

private lemma outerSingleProjection_comp (A : ChainComplex V ℕ) (n : ℕ) :
    (outerSingle A).ιTotal down 0 n n (Nat.zero_add n) ≫ outerSingleProjection A n = 𝟙 _ := by
  rw [outerSingleProjection, ι_totalDesc]
  simp

set_option backward.isDefEq.respectTransparency false in
private def outerSingleIsoAt (A : ChainComplex V ℕ) (n : ℕ) :
    A.X n ≅ ((outerSingle A).total down).X n where
  hom := (outerSingle A).ιTotal down 0 n n (Nat.zero_add n)
  inv := outerSingleProjection A n
  hom_inv_id := outerSingleProjection_comp A n
  inv_hom_id := by
    apply total.hom_ext down
    intro p q hpq
    change p + q = n at hpq
    by_cases hp : p = 0
    · subst p
      obtain rfl : q = n := by omega
      rw [← Category.assoc, outerSingleProjection_comp, Category.id_comp, Category.comp_id]
    · have hzero := HomologicalComplex.isZero_single_obj_X down 0 A p hp
      exact ((HomologicalComplex.eval V down q).map_isZero hzero).eq_of_src _ _

/-- With just the outer zero column, totalization recovers the inner complex. -/
private def outerSingleIso (A : ChainComplex V ℕ) :
    A ≅ (outerSingle A).total down :=
  HomologicalComplex.Hom.isoOfComponents (outerSingleIsoAt A) (by
    intro n m h
    have hn : n = m + 1 := h.symm
    subst n
    change (outerSingle A).ιTotal down 0 (m + 1) (m + 1) _ ≫ _ =
      A.d (m + 1) m ≫ (outerSingle A).ιTotal down 0 m m _
    rw [ι_total_d, horizontalZero, verticalSucc _ _ _ _ (Nat.zero_add m)]
    simp only [zero_add, pow_zero, one_smul]
    rfl)

private def totalHomotopyEquiv {K M : HomologicalComplex₂ V down down}
    (e : HomotopyEquiv K M) : HomotopyEquiv (K.total down) (M.total down) where
  hom := total.map e.hom down
  inv := total.map e.inv down
  homotopyHomInvId := by
    rw [← total.map_comp, ← total.map_id K down]
    exact totalHorizontalHomotopy e.homotopyHomInvId
  homotopyInvHomId := by
    rw [← total.map_comp, ← total.map_id M down]
    exact totalHorizontalHomotopy e.homotopyInvHomId

open private ι_totalDegreeZero from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialRectangleChains

set_option backward.isDefEq.respectTransparency false in
/-- The signed total contracts by first contracting the outer simplex in the category
of inner chain complexes, then contracting the remaining inner simplex. -/
theorem totalContraction : BisimplicialRectangleChainsSpec.totalContraction.{u,v,w} := by
  intro V _ _ _ L j
  let A := (rawChains L).obj (SSet.stdSimplex.obj j.2.unop)
  let outer : HomotopyEquiv ((rawDouble L).obj (rectangle j)) (outerSingle A) :=
    ((rowsExtra j).map (rawChains L)).homotopyEquiv
  let inner : HomotopyEquiv A ((ChainComplex.single₀ V).obj (L.obj PUnit.{u+1})) :=
    ((standardExtra j.2.unop).map L).homotopyEquiv
  let middle := outerSingleIso A
  refine ⟨((totalHomotopyEquiv outer).trans (HomotopyEquiv.ofIso middle.symm)).trans inner, ?_⟩
  apply HomologicalComplex.to_single_hom_ext
  apply total.hom_ext down
  intro p q hpq
  change p + q = 0 at hpq
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hpq
  change ((rawDouble L).obj (rectangle j)).ιTotal down 0 0 0 hpq ≫
    ((total.map outer.hom down).f 0 ≫ middle.inv.f 0) ≫ inner.hom.f 0 =
      ((rawDouble L).obj (rectangle j)).ιTotal down 0 0 0 hpq ≫
        (totalAugmentation L (rectangle j)).f 0
  simp only [Category.assoc, ιTotal_map_assoc]
  have hm : (outerSingle A).ιTotal down 0 0 0 rfl ≫ middle.inv.f 0 = 𝟙 _ :=
    outerSingleProjection_comp A 0
  rw [reassoc_of% hm]
  rw [show (totalAugmentation L (rectangle j)).f 0 = _ from
    ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _, ι_totalDegreeZero]
  have hOuter : outer.hom.f 0 = (rawChains L).map ((augmentedRows j).hom.app (op ⦋0⦌)) := by
    let W := ((SimplicialObject.Augmented.whiskering _ _).obj (rawChains L)).obj (augmentedRows j)
    change (AlternatingFaceMapComplex.ε.app W).f 0 = _
    rw [AlternatingFaceMapComplex.ε_app_f_zero]
    change (rawChains L).map _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
  have hInner : inner.hom.f 0 =
      L.map (↾fun _ => PUnit.unit) := by
    let W := ((SimplicialObject.Augmented.whiskering _ _).obj L).obj
      (collapse (SSet.stdSimplex.obj j.2.unop))
    change (AlternatingFaceMapComplex.ε.app W).f 0 = _
    rw [AlternatingFaceMapComplex.ε_app_f_zero]
    change L.map _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
    rfl
  rw [hOuter, hInner]
  change L.map (↾fun x => (rectangleEquiv j (op ⦋0⦌) (op ⦋0⦌) x).2) ≫
    L.map (↾fun _ => PUnit.unit) = _
  rw [← L.map_comp]
  rfl

end KTheoryFoundations.BisimplicialRectangleChains
