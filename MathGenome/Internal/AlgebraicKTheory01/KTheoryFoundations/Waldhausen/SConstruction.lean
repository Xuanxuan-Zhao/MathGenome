import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.ShuffleTriangulation
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.SConstruction
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Waldhausen.Category
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Analysis.Convex.PathConnected

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial unitInterval Topology

universe u v w z

namespace KTheoryFoundations.Waldhausen

set_option backward.isDefEq.respectTransparency false

abbrev Ar := SConstructionSpec.Ar
abbrev interval := @SConstructionSpec.interval
abbrev diagonal := @SConstructionSpec.diagonal
abbrev row := @SConstructionSpec.row
abbrev across := @SConstructionSpec.across
abbrev down := @SConstructionSpec.down
abbrev IsSObject := @SConstructionSpec.IsSObject
abbrev S := @SConstructionSpec.S
abbrev isWeak := @SConstructionSpec.isWeak
abbrev wS := @SConstructionSpec.wS
abbrev IsFlag := @SConstructionSpec.IsFlag
abbrev Flag := @SConstructionSpec.Flag
abbrev firstRow := @SConstructionSpec.firstRow
abbrev projection := @SConstructionSpec.projection
abbrev FlagQuotients := @SConstructionSpec.FlagQuotients
abbrev arMap := @SConstructionSpec.arMap
abbrev restrict := @SConstructionSpec.restrict
abbrev restrictWeak := @SConstructionSpec.restrictWeak
abbrev simplicialS := @SConstructionSpec.simplicialS
abbrev simplicialWeakS := @SConstructionSpec.simplicialWeakS
abbrev doubleNerve := @SConstructionSpec.doubleNerve
abbrev zeroFlag := @SConstructionSpec.zeroFlag
abbrev realizedS := @SConstructionSpec.realizedS
abbrev realizedBasepoint := @SConstructionSpec.realizedBasepoint
abbrev KSpace := @SConstructionSpec.KSpace
abbrev KBasepoint := @SConstructionSpec.KBasepoint

variable {C : Type u} [Category.{v} C] {W : WaldhausenStructure C} {n : ℕ}

lemma diagonalIsZero (A : S W n) (i : Fin (n + 1)) :
    IsZero (A.obj.obj (diagonal i)) :=
  A.property.1 i ▸ W.zeroIsZero

/-- The constant chosen-zero diagram is a zero object of the S-category. -/
theorem zeroFlag_isZero (W : WaldhausenStructure C) (n : ℕ) : IsZero (zeroFlag W n) :=
  IsZero.of_full_of_faithful_of_isZero
    (ObjectProperty.ι (IsSObject W)) _ ((zeroFlag W n).obj.isZero (fun _ => W.zeroIsZero))

/-- An entry of an S-diagram is the quotient of the indicated two stages. -/
theorem entryPushout (A : S W n) (p : Ar n) :
    IsPushout (((firstRow W n).obj A).obj.map (homOfLE p.property))
      (W.zeroIsZero.from_ _) (projection A.obj p) (W.zeroIsZero.to_ _) := by
  let e := eqToIso (A.property.1 p.val.1)
  have h := A.property.2.2 0 p.val.1 p.val.2 (Fin.zero_le _) p.property
  refine h.of_iso (.refl _) (.refl _) e (.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
  · exact W.zeroIsZero.eq_of_tgt _ _
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · exact (diagonalIsZero A p.val.1).eq_of_src _ _

/-- Closure under composition identifies the all-arrows flag condition with
the condition on its consecutive stages. -/
theorem isFlag_iff_consecutive (X : Fin (n + 1) ⥤ C) :
    IsFlag W X ↔ X.obj 0 = W.zero ∧
      ∀ i : Fin n, W.cofibrations (X.map (homOfLE i.castSucc_le_succ)) := by
  refine ⟨fun h => ⟨h.1, fun i => h.2 _ _ i.castSucc_le_succ⟩, fun h => ⟨h.1, ?_⟩⟩
  have aux (d : ℕ) : ∀ (i j : Fin (n + 1)) (e : i.val + d = j.val),
      W.cofibrations (X.map (homOfLE (show i ≤ j by omega))) := by
    induction d with
    | zero =>
      intro i j e
      have eq : i = j := Fin.ext (by omega)
      subst j
      change W.cofibrations (X.map (𝟙 i))
      rw [X.map_id]
      exact W.cofibrations.id_mem _
    | succ d ih =>
      intro i j e
      let k : Fin n := ⟨i.val + d, by omega⟩
      have ej : k.succ = j := Fin.ext e
      have step (j' : Fin (n + 1)) (ej' : k.succ = j') (h' : i ≤ j') :
          W.cofibrations (X.map (homOfLE h')) := by
        subst j'
        have hk : i ≤ k.castSucc := by
          change i.val ≤ i.val + d
          omega
        change W.cofibrations (X.map (homOfLE hk ≫ homOfLE k.castSucc_le_succ))
        rw [X.map_comp]
        exact W.cofibrations.comp_mem _ _ (ih i k.castSucc rfl) (h.2 k)
      exact step j ej _
  intro i j hij
  exact aux (j.val - i.val) i j (by omega)

namespace FlagQuotients

variable {X : Flag W n} (Q : FlagQuotients W X)

private def map {p q : Ar n} (h : p ≤ q) : Q.obj p ⟶ Q.obj q :=
  (Q.pushout p).desc (X.obj.map (homOfLE h.2) ≫ Q.π q) (W.zeroIsZero.to_ _) (by
    rw [← Category.assoc, ← X.obj.map_comp]
    have eq : (homOfLE p.property ≫ homOfLE h.2 :
        p.val.1 ⟶ q.val.2) = homOfLE h.1 ≫ homOfLE q.property := Subsingleton.elim _ _
    rw [eq, X.obj.map_comp, Category.assoc, (Q.pushout q).w, ← Category.assoc]
    congr 1
    exact W.zeroIsZero.eq_of_tgt _ _)

@[reassoc (attr := simp)]
private lemma π_map {p q : Ar n} (h : p ≤ q) :
    Q.π p ≫ Q.map h = X.obj.map (homOfLE h.2) ≫ Q.π q :=
  (Q.pushout p).inl_desc _ _ _

/-- Extend quotient choices to a functor by their universal properties. -/
def diagram : Ar n ⥤ C where
  obj := Q.obj
  map f := Q.map (leOfHom f)
  map_id p := by
    apply (Q.pushout p).hom_ext
    · rw [π_map, Category.comp_id]
      change X.obj.map (𝟙 p.val.2) ≫ _ = _
      simp
    · exact W.zeroIsZero.eq_of_src _ _
  map_comp {p q r} f g := by
    apply (Q.pushout p).hom_ext
    · rw [π_map, π_map_assoc, π_map, ← Category.assoc, ← X.obj.map_comp]
      rfl
    · exact W.zeroIsZero.eq_of_src _ _

private lemma rowSquare {i j k : Fin (n + 1)} (h : i ≤ j) (l : j ≤ k) :
    IsPushout (X.obj.map (homOfLE l)) (Q.π (interval i j h))
      (Q.π (interval i k (h.trans l))) (Q.diagram.map (across h l)) := by
  have hp := Q.pushout (interval i k (h.trans l))
  have he : X.obj.map (homOfLE (h.trans l)) =
      X.obj.map (homOfLE h) ≫ X.obj.map (homOfLE l) := (X.obj.map_comp (homOfLE h) (homOfLE l))
  change IsPushout (X.obj.map (homOfLE (h.trans l))) _ _ _ at hp
  rw [he] at hp
  have hq := Q.pushout (interval i j h)
  have e : W.zeroIsZero.to_ (Q.obj (interval i k (h.trans l))) =
      W.zeroIsZero.to_ (Q.obj (interval i j h)) ≫ Q.diagram.map (across h l) :=
    W.zeroIsZero.eq_of_src _ _
  change IsPushout _ _ _ (W.zeroIsZero.to_ (Q.obj (interval i k (h.trans l)))) at hp
  rw [e] at hp
  exact hp.of_left (Q.π_map (p := interval i j h) (q := interval i k (h.trans l))
    ⟨le_rfl, l⟩).symm hq

private lemma sameTop {i j k : Fin (n + 1)} (h : i ≤ j) (l : j ≤ k) :
    IsPushout (X.obj.map (homOfLE l))
      (Q.π (interval i j h) ≫ Q.diagram.map (down h le_rfl))
      (Q.π (interval i k (h.trans l)) ≫ Q.diagram.map (down h l))
      (Q.diagram.map (across le_rfl l)) := by
  simpa only [diagram, π_map, show (homOfLE (le_rfl : k ≤ k)) = 𝟙 k from rfl,
    show (homOfLE (le_rfl : j ≤ j)) = 𝟙 j from rfl, X.obj.map_id, Category.id_comp]
    using Q.rowSquare (le_rfl : j ≤ j) l

/-- Every system of chosen quotients of a cofibration flag supplies an S-diagram. -/
def extend : S W n :=
  ⟨Q.diagram, Q.diag,
    fun _ j k h l => W.cofibration_of_isPushout (Q.rowSquare h l) (X.property.2 j k l),
    fun _ _ _ h l => (Q.sameTop h l).of_top
      ((Q.diagram.map_comp (across h l) (down h l)).symm.trans
        (Q.diagram.map_comp (down h le_rfl) (across le_rfl l))) (Q.rowSquare h l)⟩

/-- The projection from a flag stage to its quotient by stage zero is an isomorphism. -/
def firstRowIso : X ≅ (firstRow W n).obj Q.extend := by
  let hX : IsZero (X.obj.obj 0) := X.property.1 ▸ W.zeroIsZero
  letI : IsIso (W.zeroIsZero.from_ (X.obj.obj 0)) :=
    hX.isIso W.zeroIsZero (W.zeroIsZero.from_ (X.obj.obj 0))
  letI (j : Fin (n + 1)) : IsIso (Q.π (row j)) :=
    (Q.pushout (row j)).isIso_inl_of_isIso (inferInstanceAs
      (IsIso (W.zeroIsZero.from_ (X.obj.obj 0))))
  apply ObjectProperty.isoMk
  exact NatIso.ofComponents (fun j => asIso (Q.π (row j))) (fun {i j} f =>
    (Q.π_map (p := row i) (q := row j) ⟨le_rfl, leOfHom f⟩).symm)

/-- Choose the quotient over zero, retaining the specified zero on the diagonal. -/
def choose (X : Flag W n) : FlagQuotients W X := by
  have H (p : Ar n) : ∃ (Y : C) (π : X.obj.obj p.val.2 ⟶ Y),
      IsPushout (X.obj.map (homOfLE p.property)) (W.zeroIsZero.from_ _) π
        (W.zeroIsZero.to_ _) ∧ (p.val.1 = p.val.2 → Y = W.zero) := by
    obtain ⟨⟨i, j⟩, hij⟩ := p
    by_cases he : i = j
    · subst j
      exact ⟨W.zero, W.zeroIsZero.from_ _, by
        change IsPushout (X.obj.map (𝟙 i)) _ _ _
        rw [X.obj.map_id, show W.zeroIsZero.to_ W.zero = 𝟙 W.zero from
          W.zeroIsZero.eq_of_src _ _]
        exact IsPushout.of_id_fst, fun _ => rfl⟩
    · obtain ⟨Y, π, hπ⟩ := exists_cofibrationSequence W (X.property.2 i j hij)
      exact ⟨Y, π, hπ.2, fun h => (he h).elim⟩
  exact { obj := fun p => (H p).choose
          π := fun p => (H p).choose_spec.choose
          pushout := fun p => (H p).choose_spec.choose_spec.1
          diag := fun i => (H (diagonal i)).choose_spec.choose_spec.2 rfl }

end FlagQuotients

theorem firstRow_essSurj (W : WaldhausenStructure C) (n : ℕ) :
    (firstRow W n).EssSurj where
  mem_essImage X := ⟨(FlagQuotients.choose X).extend, ⟨(FlagQuotients.choose X).firstRowIso.symm⟩⟩

@[reassoc]
lemma projection_naturality (A : Ar n ⥤ C) {p q : Ar n} (f : p ⟶ q) :
    A.map (row.toFunctor.map (homOfLE (leOfHom f).2)) ≫ projection A q =
      projection A p ≫ A.map f := by
  rw [← A.map_comp, ← A.map_comp]
  rfl

/-- A transformation of flags extends uniquely to the chosen quotients. -/
def liftFirstRow {A B : S W n} (f : (firstRow W n).obj A ⟶ (firstRow W n).obj B) :
    A ⟶ B := by
  let α (p : Ar n) : A.obj.obj p ⟶ B.obj.obj p :=
    (entryPushout A p).desc (f.hom.app p.val.2 ≫ projection B.obj p) (W.zeroIsZero.to_ _) (by
      rw [← Category.assoc, f.hom.naturality, Category.assoc, (entryPushout B p).w,
        ← Category.assoc]
      congr 1
      exact W.zeroIsZero.eq_of_tgt _ _)
  have hα (p : Ar n) : projection A.obj p ≫ α p =
      f.hom.app p.val.2 ≫ projection B.obj p :=
    (entryPushout A p).inl_desc _ _ _
  refine ⟨⟨α, fun {p q} g => ?_⟩⟩
  apply (entryPushout A p).hom_ext
  · rw [← Category.assoc (projection A.obj p), ← projection_naturality,
      Category.assoc, hα, reassoc_of% hα, ← projection_naturality B.obj]
    exact (f.hom.naturality_assoc (homOfLE (leOfHom g).2) _)
  · exact W.zeroIsZero.eq_of_src _ _

@[reassoc]
lemma liftFirstRow_π {A B : S W n} (f : (firstRow W n).obj A ⟶ (firstRow W n).obj B)
    (p : Ar n) : projection A.obj p ≫ (liftFirstRow f).hom.app p =
      f.hom.app p.val.2 ≫ projection B.obj p :=
  (entryPushout A p).inl_desc _ _ _

def firstRowFullyFaithful (W : WaldhausenStructure C) (n : ℕ) :
    (firstRow W n).FullyFaithful where
  preimage := liftFirstRow
  map_preimage {A B} f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext j
    change (liftFirstRow f).hom.app (row j) = f.hom.app j
    have hp (T : Ar n ⥤ C) : projection T (row j) = 𝟙 _ := T.map_id _
    have h := liftFirstRow_π f (row j)
    change projection A.obj (row j) ≫ _ = f.hom.app j ≫ projection B.obj (row j) at h
    rw [hp A.obj, hp B.obj, Category.id_comp] at h
    exact h.trans (Category.comp_id (f.hom.app j))
  preimage_map {A B} f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    apply (entryPushout A p).hom_ext
    · rw [liftFirstRow_π]
      exact (f.hom.naturality (homOfLE (x := row p.val.2) (y := p)
        ⟨Fin.zero_le _, le_rfl⟩)).symm
    · exact W.zeroIsZero.eq_of_src _ _

/-- Forgetting chosen quotients gives an equivalence with cofibration flags. -/
def firstRowEquivalence (W : WaldhausenStructure C) (n : ℕ) : S W n ≌ Flag W n :=
  letI : (firstRow W n).IsEquivalence :=
    ⟨(firstRowFullyFaithful W n).faithful, (firstRowFullyFaithful W n).full,
      firstRow_essSurj W n⟩
  (firstRow W n).asEquivalence

theorem firstRow_isEquivalence (W : WaldhausenStructure C) (n : ℕ) :
    (firstRow W n).IsEquivalence :=
  (firstRowEquivalence W n).isEquivalence_functor

theorem flagExtension {X : Flag W n} (Q : FlagQuotients W X) :
    ∃ (A : S W n) (e : X ≅ (firstRow W n).obj A)
      (h : ∀ p, A.obj.obj p = Q.obj p), ∀ p,
      e.hom.hom.app p.val.2 ≫ projection A.obj p ≫ eqToHom (h p) = Q.π p := by
  refine ⟨Q.extend, Q.firstRowIso, fun _ => rfl, fun p => ?_⟩
  change Q.π (row p.val.2) ≫ Q.map (p := row p.val.2) (q := p) ⟨Fin.zero_le _, le_rfl⟩ ≫
    𝟙 _ = Q.π p
  rw [Q.π_map_assoc]
  change X.obj.map (𝟙 p.val.2) ≫ Q.π p ≫ 𝟙 _ = Q.π p
  rw [X.obj.map_id, Category.id_comp, Category.comp_id]

theorem sZero_unique (W : WaldhausenStructure C) (A : S W 0) : A = zeroFlag W 0 := by
  apply ObjectProperty.FullSubcategory.ext
  have e (p : Ar 0) : p = diagonal 0 :=
    Subtype.ext (Prod.ext (Fin.eq_zero _) (Fin.eq_zero _))
  refine CategoryTheory.Functor.ext (fun p => by rw [e p]; exact A.property.1 0)
    (fun p _ _ => ?_)
  exact ((e p).symm ▸ diagonalIsZero A 0 : IsZero (A.obj.obj p)).eq_of_src _ _

theorem firstFaceEntry (A : S W (n + 1)) (j : Fin (n + 1)) :
    ((firstRow W n).obj ((restrict W (SimplexCategory.δ 0)).obj A)).obj.obj j =
      A.obj.obj (interval (1 : Fin (n + 2)) j.succ
        (Fin.succ_le_succ_iff.mpr (Fin.zero_le j))) := rfl

theorem positiveFaceEntry (A : S W (n + 1)) (i : Fin (n + 2)) (hi : i ≠ 0)
    (j : Fin (n + 1)) :
    ((firstRow W n).obj ((restrict W (SimplexCategory.δ i)).obj A)).obj.obj j =
      A.obj.obj (row (i.succAbove j)) := by
  have h : i.succAbove (0 : Fin (n + 1)) = 0 := by
    rw [Fin.succAbove_of_castSucc_lt]
    · simp
    · exact Fin.pos_iff_ne_zero.mpr hi
  change A.obj.obj (arMap (SimplexCategory.δ i) (row j)) = _
  congr 1
  apply Subtype.ext
  exact Prod.ext h rfl

theorem lastFaceEntry (A : S W (n + 1)) (j : Fin (n + 1)) :
    ((firstRow W n).obj ((restrict W (SimplexCategory.δ (Fin.last (n + 1)))).obj A)).obj.obj j =
      A.obj.obj (row j.castSucc) := by
  rw [positiveFaceEntry A _ (by intro h; have := congrArg Fin.val h; simp at this), Fin.succAbove_last]

theorem degeneracyEntry (A : S W n) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    ((firstRow W (n + 1)).obj ((restrict W (SimplexCategory.σ i)).obj A)).obj.obj j =
      A.obj.obj (row (i.predAbove j)) := by
  rfl

theorem degeneracy_repeats (A : S W n) (i : Fin (n + 1)) :
    ((firstRow W (n + 1)).obj ((restrict W (SimplexCategory.σ i)).obj A)).obj.obj i.castSucc =
      ((firstRow W (n + 1)).obj ((restrict W (SimplexCategory.σ i)).obj A)).obj.obj i.succ := by
  simp only [degeneracyEntry, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]

/-- The arrow between the two copies of the repeated stage is its identity. -/
theorem degeneracy_repeatMap (A : S W n) (i : Fin (n + 1)) :
    ((firstRow W (n + 1)).obj ((restrict W (SimplexCategory.σ i)).obj A)).obj.map
        (homOfLE i.castSucc_le_succ) = eqToHom (degeneracy_repeats A i) := by
  let f := arMap (SimplexCategory.σ i)
  have e : f (row i.castSucc) = f (row i.succ) := by
    change row (i.predAbove i.castSucc) = row (i.predAbove i.succ)
    simp
  change A.obj.map (homOfLE _) = eqToHom _
  exact (congrArg A.obj.map (Subsingleton.elim _ (eqToHom e))).trans (eqToHom_map _ e)

theorem degeneracy_repeatIdentity (A : S W n) (i : Fin (n + 1)) :
    let R := ((firstRow W (n + 1)).obj ((restrict W (SimplexCategory.σ i)).obj A)).obj
    ∃ e : R.obj i.castSucc = R.obj i.succ, R.map (homOfLE i.castSucc_le_succ) = eqToHom e :=
  ⟨degeneracy_repeats A i, degeneracy_repeatMap A i⟩

private def lengthOneFlag (W : WaldhausenStructure C) (A : C) : Flag W 1 :=
  ⟨ComposableArrows.mk₁ (W.zeroIsZero.to_ A), rfl, by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact W.cofibrations.id_mem _
    · exact W.cofibration_from_zero _ _
    · contradiction
    · exact W.cofibrations.id_mem _⟩

/-- Length-one diagrams evaluate to their sole potentially nonzero entry. -/
def evalOne (W : WaldhausenStructure C) : S W 1 ⥤ C where
  obj A := A.obj.obj (row 1)
  map f := f.hom.app (row 1)

theorem evalOne_essSurj (W : WaldhausenStructure C) : (evalOne W).EssSurj where
  mem_essImage A := by
    let Q := FlagQuotients.choose (lengthOneFlag W A)
    exact ⟨Q.extend, ⟨(Q.firstRowIso.inv.hom.app 1 |> asIso)⟩⟩

def evalOneFullyFaithful (W : WaldhausenStructure C) : (evalOne W).FullyFaithful := by
  let R := firstRowFullyFaithful W 1
  let lift {A B : S W 1} (f : (evalOne W).obj A ⟶ (evalOne W).obj B) :
      (firstRow W 1).obj A ⟶ (firstRow W 1).obj B :=
    ⟨ComposableArrows.homMk₁ ((diagonalIsZero A 0).to_ _) f
      ((diagonalIsZero A 0).eq_of_src _ _)⟩
  refine ⟨fun f => R.preimage (lift f), ?_, ?_⟩
  · intro A B f
    have h := congrArg (fun g : (firstRow W 1).obj A ⟶ (firstRow W 1).obj B =>
      g.hom.app 1) (R.map_preimage (lift f))
    exact h
  · intro A B f
    suffices h : lift ((evalOne W).map f) = (firstRow W 1).map f by
      rw [h, R.preimage_map]
    apply ObjectProperty.hom_ext
    apply ComposableArrows.hom_ext₁
    · exact (diagonalIsZero A 0).eq_of_src _ _
    · rfl

/-- At length one the S-category is equivalent to the original category. -/
def sOneEquivalence (W : WaldhausenStructure C) : S W 1 ≌ C :=
  letI : (evalOne W).IsEquivalence :=
    ⟨(evalOneFullyFaithful W).faithful, (evalOneFullyFaithful W).full, evalOne_essSurj W⟩
  (evalOne W).asEquivalence

theorem sOne_isEquivalence (W : WaldhausenStructure C) : (evalOne W).IsEquivalence :=
  (sOneEquivalence W).isEquivalence_functor

/-- At length two the two nonzero stages and the third entry form a cofibration sequence. -/
theorem sTwo_cofibrationSequence (A : S W 2) :
    IsCofibrationSequence W
      (A.obj.map (across (i := 0) (j := 1) (k := 2) (by decide) (by decide)))
      (A.obj.map (down (i := 0) (j := 1) (k := 2) (by decide) (by decide))) :=
  ⟨A.property.2.1 0 1 2 (by decide) (by decide),
    entryPushout A (interval 1 2 (by decide))⟩

private def lengthTwoFlag (W : WaldhausenStructure C) {X Y : C} (f : X ⟶ Y)
    (hf : W.cofibrations f) : Flag W 2 :=
  ⟨ComposableArrows.mk₂ (W.zeroIsZero.to_ X) f, rfl, by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact W.cofibrations.id_mem _
    · exact W.cofibration_from_zero _ _
    · exact W.cofibration_from_zero _ _
    · contradiction
    · exact W.cofibrations.id_mem _
    · exact hf
    · contradiction
    · contradiction
    · exact W.cofibrations.id_mem _⟩

/-- Replace the chosen quotient at one nondiagonal entry. -/
def FlagQuotients.replace {X : Flag W n} (Q : FlagQuotients W X) (p : Ar n)
    (hn : p.val.1 ≠ p.val.2) (Y : C) (π : X.obj.obj p.val.2 ⟶ Y)
    (hπ : IsPushout (X.obj.map (homOfLE p.property)) (W.zeroIsZero.from_ _) π
      (W.zeroIsZero.to_ _)) : FlagQuotients W X := by
  classical
  let choice (q : Ar n) : Σ Z : C, {f : X.obj.obj q.val.2 ⟶ Z //
      IsPushout (X.obj.map (homOfLE q.property)) (W.zeroIsZero.from_ _) f
        (W.zeroIsZero.to_ _)} :=
    if h : q = p then h.symm ▸ ⟨Y, π, hπ⟩ else ⟨Q.obj q, Q.π q, Q.pushout q⟩
  refine ⟨fun q => (choice q).1, fun q => (choice q).2.1, fun q => (choice q).2.2, ?_⟩
  intro i
  have hi : diagonal i ≠ p := fun e => hn ((congrArg (fun q : Ar n => q.val.1) e).symm.trans
    (congrArg (fun q : Ar n => q.val.2) e))
  exact (congrArg Sigma.fst (dite_eq_right hi)).trans (Q.diag i)

@[simp]
theorem FlagQuotients.replace_entry {X : Flag W n} (Q : FlagQuotients W X) (p : Ar n)
    (hn : p.val.1 ≠ p.val.2) (Y : C) (π : X.obj.obj p.val.2 ⟶ Y)
    (hπ : IsPushout (X.obj.map (homOfLE p.property)) (W.zeroIsZero.from_ _) π
      (W.zeroIsZero.to_ _)) :
    (Q.replace p hn Y π hπ).obj p = Y := by
  simp [FlagQuotients.replace]

theorem FlagQuotients.replace_projection {X : Flag W n} (Q : FlagQuotients W X) (p : Ar n)
    (hn : p.val.1 ≠ p.val.2) (Y : C) (π : X.obj.obj p.val.2 ⟶ Y)
    (hπ : IsPushout (X.obj.map (homOfLE p.property)) (W.zeroIsZero.from_ _) π
      (W.zeroIsZero.to_ _)) :
    (Q.replace p hn Y π hπ).π p ≫ eqToHom (Q.replace_entry p hn Y π hπ) = π := by
  let S₀ := Σ Z : C, {f : X.obj.obj p.val.2 ⟶ Z //
      IsPushout (X.obj.map (homOfLE p.property)) (W.zeroIsZero.from_ _) f
        (W.zeroIsZero.to_ _)}
  have H (s : S₀) (e : s = ⟨Y, π, hπ⟩) :
      s.2.1 ≫ eqToHom (congrArg Sigma.fst e) = π := by subst s; simp
  apply H
  exact ite_eq_left rfl

/-- Every specified cofibration sequence is realized by a length-two diagram,
with the induced projection respecting its given quotient map. -/
theorem cofibrationSequence_realized {X Y Z : C} (f : X ⟶ Y) (q : Y ⟶ Z)
    (h : IsCofibrationSequence W f q) :
    ∃ (A : S W 2) (e₁ : X ≅ A.obj.obj (row 1)) (e₂ : Y ≅ A.obj.obj (row 2))
      (e₃ : A.obj.obj (interval 1 2 (by decide)) ≅ Z),
      f ≫ e₂.hom = e₁.hom ≫ A.obj.map (across (i := 0) (j := 1) (k := 2)
        (by decide) (by decide)) ∧ e₂.hom ≫ projection A.obj (interval 1 2 (by decide)) ≫
        e₃.hom = q := by
  let F := lengthTwoFlag W f h.1
  let p : Ar 2 := interval 1 2 (by decide)
  let Q := FlagQuotients.choose F
  have hp : p.val.1 ≠ p.val.2 := by decide
  let R := Q.replace p hp Z q h.2
  let e₃ := eqToIso (Q.replace_entry p hp Z q h.2)
  let e := (ObjectProperty.ι (IsFlag W)).mapIso R.firstRowIso
  refine ⟨R.extend, e.app (1 : Fin 3), e.app (2 : Fin 3), e₃, ?_, ?_⟩
  · exact R.firstRowIso.hom.hom.naturality (homOfLE (show (1 : Fin 3) ≤ 2 by decide))
  · change R.π (row 2) ≫ R.map (p := row 2) (q := p) ⟨Fin.zero_le _, le_rfl⟩ ≫
      e₃.hom = q
    rw [R.π_map_assoc, show F.obj.map (homOfLE (show (2 : Fin 3) ≤ 2 by decide)) = 𝟙 _ from
      F.obj.map_id _]
    exact (Category.id_comp _).trans (Q.replace_projection p hp Z q h.2)

variable {D : Type u} [Category.{v} D]

abbrev normalizedObj := @SConstructionSpec.normalizedObj
abbrev normalizationIso := @SConstructionSpec.normalizationIso
abbrev normalizeZeros := @SConstructionSpec.normalizeZeros
abbrev mapSStrict := @SConstructionSpec.mapSStrict
abbrev mapWeakSStrict := @SConstructionSpec.mapWeakSStrict
abbrev exactWeakS := @SConstructionSpec.exactWeakS
abbrev exactDoubleNerve := @SConstructionSpec.exactDoubleNerve

abbrev KMapStrict := @SConstructionSpec.KMapStrict
abbrev KMap := @SConstructionSpec.KMap

theorem exactIdentity (W : WaldhausenStructure C) : IsExact W W (𝟭 C) :=
  ⟨W.zeroIsZero, fun {_ _} _ h => h, fun {_ _} _ h => h, fun {_ _ _ _ _ _ _ _} _ h => h⟩

theorem exactComposite {E : Type u} [Category.{v} E]
    {V : WaldhausenStructure D} {T : WaldhausenStructure E} {F : C ⥤ D} {G : D ⥤ E}
    (hF : IsExact W V F) (hG : IsExact V T G) : IsExact W T (F ⋙ G) :=
  SConstructionSpec.exactComposite hF hG

theorem exactDoubleNerve_id (W : WaldhausenStructure C) :
    exactDoubleNerve W W (𝟭 C) (exactIdentity W) rfl = 𝟙 (doubleNerve W) := rfl

theorem exactDoubleNerve_comp {E : Type u} [Category.{v} E]
    {V : WaldhausenStructure D} {T : WaldhausenStructure E} {F : C ⥤ D} {G : D ⥤ E}
    (hF : IsExact W V F) (hG : IsExact V T G)
    (zF : F.obj W.zero = V.zero) (zG : G.obj V.zero = T.zero) :
    exactDoubleNerve W T (F ⋙ G) (exactComposite hF hG)
      ((congrArg G.obj zF).trans zG) =
      exactDoubleNerve W V F hF zF ≫ exactDoubleNerve V T G hG zG := rfl

theorem KMapStrict_id (W : WaldhausenStructure C) (h : IsExact W W (𝟭 C)) (p : KSpace W) :
    (KMapStrict W W (𝟭 C) h rfl).map p = p := by
  ext t
  change (Topology.bisimplicialRealization.map
    (exactDoubleNerve W W (𝟭 C) (exactIdentity W) rfl)) (p t) = p t
  rw [exactDoubleNerve_id, CategoryTheory.Functor.map_id]
  rfl

theorem KMapStrict_comp {E : Type u} [Category.{v} E]
    {V : WaldhausenStructure D} {T : WaldhausenStructure E} {F : C ⥤ D} {G : D ⥤ E}
    (hF : IsExact W V F) (hG : IsExact V T G)
    (zF : F.obj W.zero = V.zero) (zG : G.obj V.zero = T.zero) (p : KSpace W) :
    (KMapStrict W T (F ⋙ G) (exactComposite hF hG) ((congrArg G.obj zF).trans zG)).map p =
      (KMapStrict V T G hG zG).map ((KMapStrict W V F hF zF).map p) := by
  ext t
  change (Topology.bisimplicialRealization.map
    (exactDoubleNerve W T (F ⋙ G) (exactComposite hF hG) _)) (p t) =
    (Topology.bisimplicialRealization.map (exactDoubleNerve V T G hG zG))
      ((Topology.bisimplicialRealization.map (exactDoubleNerve W V F hF zF)) (p t))
  rw [exactDoubleNerve_comp hF hG zF zG, Functor.map_comp]
  rfl

section Normalization

open Classical

variable {E : Type u} [Category.{v} E] {V : WaldhausenStructure D} {T : WaldhausenStructure E}

theorem exact_preserves_isZero {G : D ⥤ E} (hG : IsExact V T G) {X : D} (hX : IsZero X) :
    IsZero (G.obj X) :=
  hG.1.of_iso (G.mapIso (hX.iso V.zeroIsZero))

private lemma normalization_obj_comp {G : D ⥤ E} (hG : IsExact V T G) (X : D) :
    normalizedObj T (G.obj (normalizedObj V X)) = normalizedObj T (G.obj X) := by
  by_cases h : IsZero X
  · simp only [SConstructionSpec.normalizedObj, ite_eq_left h, ite_eq_left hG.1,
      ite_eq_left (exact_preserves_isZero hG h)]
  · rw [show normalizedObj V X = X from ite_eq_right h]

private lemma normalization_iso_comp {G : D ⥤ E} (hG : IsExact V T G) (X : D) :
    G.map (normalizationIso V X).hom ≫
      (normalizationIso T (G.obj (normalizedObj V X))).hom ≫
      eqToHom (normalization_obj_comp hG X) = (normalizationIso T (G.obj X)).hom := by
  by_cases h : IsZero X
  · exact (exact_preserves_isZero hG h).eq_of_src _ _
  · let e : normalizedObj V X = X := ite_eq_right h
    have he : (normalizationIso V X).hom = eqToHom e.symm := by
      simp only [normalizationIso, SConstructionSpec.normalizationIso, dite_eq_right h, eqToIso.hom]
    rw [he, eqToHom_map]
    have transport (Y Z : E) (g : Y = Z) :
        eqToHom g.symm ≫ (normalizationIso T Y).hom ≫
          eqToHom (congrArg (normalizedObj T) g) = (normalizationIso T Z).hom := by
      subst Z
      simp
    exact transport _ _ (congrArg G.obj e)

/-- Normalizing the intermediate values has no effect after final normalization. -/
theorem normalize_comp {G : D ⥤ E} (hG : IsExact V T G) :
    normalizeZeros V ⋙ G ⋙ normalizeZeros T = G ⋙ normalizeZeros T := by
  refine CategoryTheory.Functor.ext (normalization_obj_comp hG) (fun X Y f => ?_)
  have nat (X : D) := normalization_iso_comp hG X
  let e (X : D) := G.mapIso (normalizationIso V X) ≪≫
    normalizationIso T (G.obj (normalizedObj V X))
  have hn (X : D) : (e X).hom ≫ eqToHom (normalization_obj_comp hG X) =
      (normalizationIso T (G.obj X)).hom := by
    simpa only [e, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Category.assoc] using nat X
  have hmap : (normalizeZeros V ⋙ G ⋙ normalizeZeros T).map f =
      (e X).inv ≫ G.map f ≫ (e Y).hom := by
    change (normalizationIso T (G.obj (normalizedObj V X))).inv ≫
      G.map ((normalizationIso V X).inv ≫ f ≫ (normalizationIso V Y).hom) ≫
        (normalizationIso T (G.obj (normalizedObj V Y))).hom = _
    simp only [e, CategoryTheory.Functor.map_comp, Iso.trans_hom, Iso.trans_inv,
      CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv, Category.assoc]
  rw [hmap]
  have hinv : (e X).inv = eqToHom (normalization_obj_comp hG X) ≫
      (normalizationIso T (G.obj X)).inv := by
    rw [Iso.eq_comp_inv, ← hn X, Iso.inv_hom_id_assoc]
  have hhom : (e Y).hom = (normalizationIso T (G.obj Y)).hom ≫
      eqToHom (normalization_obj_comp hG Y).symm := by
    rw [← hn Y, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hinv, hhom]
  change _ = eqToHom _ ≫ ((normalizationIso T (G.obj X)).inv ≫ G.map f ≫
    (normalizationIso T (G.obj Y)).hom) ≫ eqToHom _
  simp only [Category.assoc]

theorem KMap_comp {F : C ⥤ D} {G : D ⥤ E}
    (hF : IsExact W V F) (hG : IsExact V T G) (p : KSpace W) :
    (KMap W T (F ⋙ G) (exactComposite hF hG)).map p =
      (KMap V T G hG).map ((KMap W V F hF).map p) := by
  let F' := F ⋙ normalizeZeros V
  let G' := G ⋙ normalizeZeros T
  have hF' : IsExact W V F' := exactComposite hF (SConstructionSpec.normalize_isExact V)
  have hG' : IsExact V T G' := exactComposite hG (SConstructionSpec.normalize_isExact T)
  have zF' : F'.obj W.zero = V.zero := ite_eq_left hF.1
  have zG' : G'.obj V.zero = T.zero := ite_eq_left hG.1
  have eq : F' ⋙ G' = (F ⋙ G) ⋙ normalizeZeros T :=
    congrArg (fun H => F ⋙ H) (normalize_comp hG)
  have transport (H H' : C ⥤ E) (e : H = H') (h : IsExact W T H) (z : H.obj W.zero = T.zero)
      (h' : IsExact W T H') (z' : H'.obj W.zero = T.zero) :
      KMapStrict W T H h z = KMapStrict W T H' h' z' := by subst H'; rfl
  exact (congrArg (fun f : Topology.BasedMap (KBasepoint W) (KBasepoint T) => f.map p)
    (transport _ _ eq _ _ _ _)).symm.trans (KMapStrict_comp hF' hG' zF' zG' p)

end Normalization


namespace RealizationCylinder

open MonoidalCategory CartesianMonoidalCategory
open Convexity
open P202Specs.ShuffleModel (LatticePath)
open scoped BigOperators

universe a

private abbrev R := Topology.realization.{a}

private abbrev simplex (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n + 1))

/-- Evaluate the characteristic map associated with a labelled simplex in barycentric coordinates. -/
private def chart {X : SSet.{a}} {n : ℕ} (x : X _⦋n⦌) : C(simplex n, R.obj X) :=
  (R.map (SSet.yonedaEquiv.symm x)).hom.comp
    ⟨(SimplexCategory.toTopHomeo ⦋n⦌).symm, (SimplexCategory.toTopHomeo ⦋n⦌).symm.continuous⟩

private lemma chart_map {X Y : SSet.{a}} {n : ℕ} (f : X ⟶ Y) (x : X _⦋n⦌)
    (w : simplex n) :
    R.map f (chart x w) = chart (f.app _ x) w := by
  change R.map f (R.map (SSet.yonedaEquiv.symm x) _) = _
  rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, SSet.yonedaEquiv_symm_comp]
  rfl

private lemma chart_restrict {X : SSet.{a}} {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌)
    (w : simplex m) :
    chart (X.map f.op x) w = chart x (w.map f.toOrderHom) := by
  change R.map (SSet.yonedaEquiv.symm (X.map f.op x)) _ = R.map (SSet.yonedaEquiv.symm x) _
  rw [← SSet.yonedaEquiv_symm_naturality_left, CategoryTheory.Functor.map_comp, TopCat.comp_app]
  exact congrArg (R.map (SSet.yonedaEquiv.symm x)).hom
    ((SimplexCategory.toTopHomeo_symm_naturality_apply.{a} f w).symm)

private lemma chart_std {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (w : simplex m) :
    chart (SSet.stdSimplex.objEquiv.{a}.symm f) w =
      (SimplexCategory.toTopHomeo ⦋n⦌).symm (w.map f.toOrderHom) := by
  have h := chart_restrict f (SSet.stdSimplex.objEquiv.{a}.symm (𝟙 ⦋n⦌)) w
  rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id] at h
  refine h.trans ?_
  change R.map (SSet.yonedaEquiv.symm _) _ = _
  rw [SSet.yonedaEquiv_symm_stdSimplex_id, CategoryTheory.Functor.map_id]
  rfl

private lemma chart_surj {X : SSet.{a}} (x : R.obj X) :
    ∃ (n : ℕ) (a : X _⦋n⦌) (w : simplex n), chart a w = x := by
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget TopCat) (Topology.realizationCoconeIsColimit X)) x
  let n := j.unop.1.unop.len
  let w : simplex n := (SimplexCategory.toTopHomeo ⦋n⦌)
    (SSet.toTopSimplex.inv.app ⦋n⦌ y)
  refine ⟨n, j.unop.2, w, ?_⟩
  change R.map (SSet.yonedaEquiv.symm j.unop.2) ((SimplexCategory.toTopHomeo ⦋n⦌).symm w) = x
  rw [(SimplexCategory.toTopHomeo ⦋n⦌).symm_apply_apply]
  exact hy

private def pathSimplex {m n : ℕ} (s : LatticePath m n) :
    (Δ[m] ⊗ Δ[n] : SSet.{a}) _⦋m + n⦌ :=
  SSet.prodStdSimplex.objEquiv.symm (OrderHom.prod s.horizontal s.vertical)

private lemma chart_path_surj {p : ℕ} (x : R.obj (Δ[p] ⊗ Δ[1] : SSet.{a})) :
    ∃ (s : LatticePath p 1) (w : simplex (p + 1)), chart (pathSimplex s) w = x := by
  obtain ⟨n, z, w, rfl⟩ := chart_surj x
  have htop : (⨆ z : (Δ[p] ⊗ Δ[1] : SSet.{a}).nonDegenerate (p + 1),
      SSet.Subcomplex.ofSimplex z.val) = ⊤ := by
    apply (SSet.prodStdSimplex.subcomplex_eq_top_iff _ rfl).2
    intro z hz
    exact (le_iSup (fun z : (Δ[p] ⊗ Δ[1] : SSet.{a}).nonDegenerate (p + 1) =>
      SSet.Subcomplex.ofSimplex z.val) ⟨z, hz⟩) _ (SSet.Subcomplex.mem_ofSimplex_obj z)
  have hz : z ∈ (⨆ (z : (Δ[p] ⊗ Δ[1] : SSet.{a}).nonDegenerate (p + 1)),
      SSet.Subcomplex.ofSimplex z.val).obj _ := by rw [htop]; trivial
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hz
  obtain ⟨q, hq⟩ := hz
  obtain ⟨f, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff q.val _).1 hq
  let F := SSet.prodStdSimplex.objEquiv q.val
  let s : LatticePath p 1 :=
    ⟨⟨OrderHom.fst.comp F, OrderHom.snd.comp F⟩, fun i =>
      congrArg Fin.val (DFunLike.congr_fun ((SSet.prodStdSimplex.nonDegenerate_max_dim_iff
        q.val rfl).1 q.property) i)⟩
  refine ⟨s, w.map f.toOrderHom, ?_⟩
  have he : pathSimplex.{a} s = q.val := (SSet.prodStdSimplex.objEquiv.left_inv q.val)
  rw [he]
  exact (chart_restrict f q.val w).symm

private def stdPrismProjection (n : ℕ) : C(R.obj (Δ[n] ⊗ Δ[1]), simplex n × simplex 1) :=
  ((⟨⦋n⦌.toTopHomeo, ⦋n⦌.toTopHomeo.continuous⟩ : C(R.obj Δ[n], simplex n)).comp
      (R.map (fst Δ[n] Δ[1])).hom).prodMk
    ((⟨⦋1⦌.toTopHomeo, ⦋1⦌.toTopHomeo.continuous⟩ : C(R.obj Δ[1], simplex 1)).comp
      (R.map (snd Δ[n] Δ[1])).hom)

private lemma stdProjection_chart {n : ℕ} (s : LatticePath n 1) (w : simplex (n + 1)) :
    stdPrismProjection.{a} n (chart (pathSimplex s) w) =
      P202Specs.ShuffleModel.parametrization s w := by
  apply Prod.ext
  · change ⦋n⦌.toTopHomeo (R.map (fst Δ[n] Δ[1]) (chart (pathSimplex s) w)) = _
    rw [chart_map]
    change ⦋n⦌.toTopHomeo (chart (SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk s.horizontal)) w) = _
    rw [chart_std, Homeomorph.apply_symm_apply]
    rfl
  · change ⦋1⦌.toTopHomeo (R.map (snd Δ[n] Δ[1]) (chart (pathSimplex s) w)) = _
    rw [chart_map]
    change ⦋1⦌.toTopHomeo (chart (SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk s.vertical)) w) = _
    rw [chart_std, Homeomorph.apply_symm_apply]
    rfl


/-- The support of a point in a standard simplex gives the smallest face containing it. -/
private lemma chart_support {X : SSet.{a}} {n : ℕ} {x y : X _⦋n⦌} (w : simplex n)
    (h : ∀ (m : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌),
      (∀ i, w.weights (f.toOrderHom i) ≠ 0) → X.map f.op x = X.map f.op y) :
    chart x w = chart y w := by
  classical
  let s := w.weights.support
  let d := s.card - 1
  have hd : s.card = d + 1 := (Nat.sub_add_cancel w.support_weights_nonempty.card_pos).symm
  let e := s.orderIsoOfFin hd
  let f : ⦋d⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk
    ⟨fun i => (e i).1, fun _ _ hij => e.monotone hij⟩
  have hf : Function.Injective f.toOrderHom := fun _ _ h => e.injective (Subtype.ext h)
  obtain ⟨w', hw'⟩ := (Finsupp.mem_range_mapDomain_iff f.toOrderHom hf w.weights).2 (by
    intro i hi
    by_contra hn
    exact hi ⟨e.symm ⟨i, Finsupp.mem_support_iff.mpr hn⟩,
      congrArg Subtype.val (e.apply_symm_apply _)⟩)
  let ww : simplex d :=
    ⟨w', fun i => by
       have eq := Finsupp.mapDomain_apply_of_injective hf w' i
       rw [hw'] at eq
       exact eq ▸ w.weights_nonneg _,
     by
       have eq := Finsupp.sum_mapDomain_index_addMonoidHom (f := ⇑f.toOrderHom) (s := w')
         (fun _ => AddMonoidHom.id ℝ)
       simpa only [hw', AddMonoidHom.id_apply, StdSimplex.total] using eq.symm⟩
  have hww : ww.map f.toOrderHom = w := Convexity.StdSimplex.ext hw'
  rw [← hww, ← chart_restrict, ← chart_restrict, h d f]
  intro i
  exact Finsupp.mem_support_iff.mp (e i).property

private lemma stdPrismProjection_injective (n : ℕ) :
    Function.Injective (stdPrismProjection.{a} n) := by
  intro x y h
  obtain ⟨s, w, rfl⟩ := chart_path_surj x
  obtain ⟨t, v, rfl⟩ := chart_path_surj y
  rw [stdProjection_chart, stdProjection_chart] at h
  have hv := P202.ShuffleTriangulation.same_barycentric_coordinates s t w v h
  subst v
  apply chart_support w
  intro m f hf
  apply SSet.prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro i
  rw [SSet.prodStdSimplex.objEquiv_map_apply, SSet.prodStdSimplex.objEquiv_map_apply]
  have hpos : 0 < w.weights (f.toOrderHom i) :=
    lt_of_le_of_ne (w.weights_nonneg _) (Ne.symm (hf i))
  have hvertex := P202.ShuffleTriangulation.positive_weight_vertex_eq s t w h _ hpos
  change (s.horizontal (f.toOrderHom i), s.vertical (f.toOrderHom i)) =
    (t.horizontal (f.toOrderHom i), t.vertical (f.toOrderHom i))
  exact Prod.ext
    (StdSimplex.single_injective (StdSimplex.ext (Finsupp.ext (congrFun (congrArg Prod.fst hvertex)))))
    (StdSimplex.single_injective (StdSimplex.ext (Finsupp.ext (congrFun (congrArg Prod.snd hvertex)))))

private lemma stdPrismProjection_homeomorph (n : ℕ) : IsHomeomorph (stdPrismProjection.{a} n) := by
  let f (z : Σ _ : LatticePath n 1, simplex (n + 1)) : R.obj (Δ[n] ⊗ Δ[1]) :=
    chart (pathSimplex z.1) z.2
  have hf : Continuous f := continuous_sigma_iff.mpr fun s => (chart (pathSimplex s)).continuous
  have hs : Function.Surjective f := fun x => by
    obtain ⟨s, w, h⟩ := chart_path_surj x
    exact ⟨⟨s, w⟩, h⟩
  have : CompactSpace (R.obj (Δ[n] ⊗ Δ[1] : SSet.{a})) :=
    ⟨hs.range_eq ▸ isCompact_range hf⟩
  have (n : ℕ) : T2Space (simplex n) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
  apply isHomeomorph_iff_continuous_bijective.mpr
  refine ⟨(stdPrismProjection.{a} n).continuous, stdPrismProjection_injective n, ?_⟩
  intro y
  obtain ⟨s, w, hw⟩ := P202.ShuffleTriangulation.coverage n 1 y
  exact ⟨chart (pathSimplex s) w, (stdProjection_chart s w).trans hw⟩



private def prismProjection (X : SSet.{a}) : C(R.obj (X ⊗ Δ[1]), R.obj X × simplex 1) :=
  (R.map (fst X Δ[1])).hom.prodMk
    ((⟨⦋1⦌.toTopHomeo, ⦋1⦌.toTopHomeo.continuous⟩ : C(R.obj Δ[1], simplex 1)).comp
      (R.map (snd X Δ[1])).hom)

private lemma prismProjection_natural {X Y : SSet.{a}} (f : X ⟶ Y)
    (x : R.obj (X ⊗ Δ[1])) :
    prismProjection Y (R.map (f ▷ Δ[1]) x) =
      (R.map f (prismProjection X x).1, (prismProjection X x).2) := by
  have h₁ : R.map (f ▷ Δ[1]) ≫ R.map (fst Y Δ[1]) =
      R.map (fst X Δ[1]) ≫ R.map f := by
    simp only [← CategoryTheory.Functor.map_comp, whiskerRight_fst]
  have h₂ : R.map (f ▷ Δ[1]) ≫ R.map (snd Y Δ[1]) = R.map (snd X Δ[1]) := by
    simp only [← CategoryTheory.Functor.map_comp, whiskerRight_snd]
  exact Prod.ext (ConcreteCategory.congr_hom h₁ x)
    (congrArg ⦋1⦌.toTopHomeo (ConcreteCategory.congr_hom h₂ x))

private def stdPrism (n : ℕ) : R.obj (Δ[n] ⊗ Δ[1] : SSet.{a}) ≃ₜ R.obj Δ[n] × simplex 1 :=
  ((stdPrismProjection_homeomorph.{a} n).homeomorph (stdPrismProjection.{a} n)).trans
    (⦋n⦌.toTopHomeo.symm.prodCongr (Homeomorph.refl _))

private lemma stdPrism_apply (n : ℕ) (x : R.obj (Δ[n] ⊗ Δ[1] : SSet.{a})) :
    stdPrism n x = prismProjection Δ[n] x := by
  exact Prod.ext (⦋n⦌.toTopHomeo.symm_apply_apply _) rfl

private local instance : LocallyCompactSpace (simplex 1) :=
  StdSimplex.homeomorphI.locallyCompactSpace_iff.mpr inferInstance

private abbrev representedDiagram (X : SSet.{a}) := Presheaf.functorToRepresentables X

private def prismCocone (X : SSet.{a}) : Cocone (representedDiagram X ⋙ R) where
  pt := TopCat.of C(simplex 1, R.obj (X ⊗ Δ[1]))
  ι :=
    { app j := TopCat.ofHom (ContinuousMap.curry
        ((R.map ((Presheaf.coconeOfRepresentable X).ι.app j ▷ Δ[1])).hom.comp
          ⟨(stdPrism j.unop.1.unop.len).symm, (stdPrism j.unop.1.unop.len).symm.continuous⟩))
      naturality := by
        intro j k m
        apply ConcreteCategory.hom_ext
        intro x
        apply ContinuousMap.ext
        intro t
        let f : (Δ[j.unop.1.unop.len] : SSet.{a}) ⟶ Δ[k.unop.1.unop.len] :=
          (representedDiagram X).map m
        let g : (Δ[j.unop.1.unop.len] : SSet.{a}) ⟶ X :=
          (Presheaf.coconeOfRepresentable X).ι.app j
        let h : (Δ[k.unop.1.unop.len] : SSet.{a}) ⟶ X :=
          (Presheaf.coconeOfRepresentable X).ι.app k
        let e := stdPrism.{a} j.unop.1.unop.len
        let e' := stdPrism.{a} k.unop.1.unop.len
        change R.map (h ▷ Δ[1]) (e'.symm (R.map f x, t)) =
          R.map (g ▷ Δ[1]) (e.symm (x, t))
        have he : e'.symm (R.map f x, t) = R.map (f ▷ Δ[1]) (e.symm (x, t)) := by
          apply e'.injective
          rw [e'.apply_symm_apply]
          have eq := prismProjection_natural f (e.symm (x, t))
          change _ = stdPrism _ _
          rw [stdPrism_apply, eq, ← stdPrism_apply, e.apply_symm_apply]
        rw [he]
        have hv : f ≫ h = g := (Presheaf.coconeOfRepresentable X).w m
        have hw : R.map (f ▷ Δ[1]) ≫ R.map (h ▷ Δ[1]) = R.map (g ▷ Δ[1]) := by
          rw [← CategoryTheory.Functor.map_comp, ← comp_whiskerRight, hv]
        exact ConcreteCategory.congr_hom hw (e.symm (x, t)) }

private def prismInverse (X : SSet.{a}) : C(R.obj X × simplex 1, R.obj (X ⊗ Δ[1])) :=
  ((isColimitOfPreserves R (Presheaf.colimitOfRepresentable X)).desc (prismCocone X)).hom.uncurry

private lemma prismInverse_chart {X : SSet.{a}} {n : ℕ} (x : X _⦋n⦌)
    (s : R.obj (Δ[n] : SSet.{a})) (t : simplex 1) :
    prismInverse X (R.map (SSet.yonedaEquiv.symm x) s, t) =
      R.map (SSet.yonedaEquiv.symm x ▷ Δ[1]) ((stdPrism n).symm (s, t)) := by
  let j := Opposite.op (Functor.elementsMk X (op ⦋n⦌) x)
  have eq := (isColimitOfPreserves R (Presheaf.colimitOfRepresentable X)).fac (prismCocone X) j
  exact congrArg (fun g : TopCat.of C(simplex 1, R.obj (X ⊗ Δ[1])) => g t)
    (ConcreteCategory.congr_hom eq s)

private lemma prism_right_inv (X : SSet.{a}) (z : R.obj X × simplex 1) :
    prismProjection X (prismInverse X z) = z := by
  obtain ⟨x, t⟩ := z
  obtain ⟨n, y, w, rfl⟩ := chart_surj x
  change prismProjection X (prismInverse X (R.map (SSet.yonedaEquiv.symm y)
    (⦋n⦌.toTopHomeo.symm w), t)) = _
  rw [prismInverse_chart, prismProjection_natural, ← stdPrism_apply,
    Homeomorph.apply_symm_apply]
  rfl

private lemma prism_left_inv (X : SSet.{a}) (z : R.obj (X ⊗ Δ[1])) :
    prismInverse X (prismProjection X z) = z := by
  obtain ⟨n, ⟨x, b⟩, w, rfl⟩ := chart_surj z
  let f := SSet.yonedaEquiv.symm x
  let z := chart (show (Δ[n] ⊗ Δ[1] : SSet.{a}) _⦋n⦌ from
    (SSet.yonedaEquiv (𝟙 _), b)) w
  have h : R.map (f ▷ Δ[1]) z = chart (show (X ⊗ Δ[1]) _⦋n⦌ from (x, b)) w := by
    rw [chart_map]
    congr 2
    exact Prod.ext (SSet.yonedaEquiv_symm_app_id x) rfl
  rw [← h, prismProjection_natural]
  rw [prismInverse_chart x, ← stdPrism_apply, Homeomorph.symm_apply_apply]

private def prismHomeo (X : SSet.{a}) : R.obj (X ⊗ Δ[1]) ≃ₜ R.obj X × simplex 1 where
  toFun := prismProjection X
  invFun := prismInverse X
  left_inv := prism_left_inv X
  right_inv := prism_right_inv X
  continuous_toFun := (prismProjection X).continuous
  continuous_invFun := (prismInverse X).continuous


end RealizationCylinder

section NormalizationCylinder

open Classical MonoidalCategory CartesianMonoidalCategory

variable (W : WaldhausenStructure C)

private abbrev diagonalNerve : SSet.{max u v} :=
  Topology.bisimplicialDiagonal.obj (doubleNerve W)

private def endFunctor (b : Fin 2) : C ⥤ C :=
  if b = 0 then 𝟭 C else normalizeZeros W

private lemma endFunctor_exact (b : Fin 2) : IsExact W W (endFunctor W b) := by
  by_cases h : b = 0
  · rw [endFunctor, ite_eq_left h]; exact exactIdentity W
  · rw [endFunctor, ite_eq_right h]; exact SConstructionSpec.normalize_isExact W

private lemma endFunctor_zero (b : Fin 2) : (endFunctor W b).obj W.zero = W.zero := by
  by_cases h : b = 0
  · simp [endFunctor, h]
  · simpa [endFunctor, h, normalizeZeros, SConstructionSpec.normalizeZeros] using
      (show normalizedObj W W.zero = W.zero from ite_eq_left W.zeroIsZero)

private def endIso (b : Fin 2) : 𝟭 C ≅ endFunctor W b := by
  let e : 𝟭 C ≅ normalizeZeros W := NatIso.ofComponents (normalizationIso W)
    (fun f => by
      change f ≫ _ = _ ≫ (normalizationIso W _).inv ≫ f ≫ _
      simp)
  by_cases h : b = 0
  · exact eqToIso (ite_eq_left h).symm
  · exact e.trans (eqToIso (ite_eq_right h).symm)

private abbrev endpoint (b : Fin 2) (n : ℕ) : wS W n ⥤ wS W n :=
  mapWeakSStrict W W (endFunctor W b) (endFunctor_exact W b) (endFunctor_zero W b) n

private def endpointIso (b : Fin 2) {n : ℕ} (A : wS W n) : A ≅ (endpoint W b n).obj A := by
  let e : A.obj.obj ≅ A.obj.obj ⋙ endFunctor W b := NatIso.ofComponents
    (fun p => (endIso W b).app (A.obj.obj.obj p))
    (fun f => (endIso W b).hom.naturality (A.obj.obj.map f))
  exact WideSubcategory.isoMk (ObjectProperty.isoMk _ e)
    (fun p => W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _))
    (fun p => W.isomorphisms_le_weakEquivalences _ (MorphismProperty.isomorphisms.infer_property _))

private def changeEndpoints {n : ℕ} (x : ComposableArrows (wS W n) n)
    (b : Fin (n + 1) → Fin 2) : ComposableArrows (wS W n) n where
  obj i := (endpoint W (b i) n).obj (x.obj i)
  map {i j} f := (endpointIso W (b i) (x.obj i)).inv ≫ x.map f ≫
    (endpointIso W (b j) (x.obj j)).hom
  map_id _ := by simp
  map_comp _ _ := by simp

/-- A cylinder on the diagonal nerve, parametrized by the ordinal interval. -/
def normalizationCylinder : SSet.{max u v} where
  obj n := (diagonalNerve W).obj n × (n.unop ⟶ ⦋1⦌)
  map f := ↾fun pair => ((diagonalNerve W).map f pair.1, f.unop ≫ pair.2)
  map_id _ := by ext x <;> simp
  map_comp f g := by ext x <;> simp [Category.assoc]

/-- The simplicial homotopy which replaces every zero object by the chosen zero. -/
def normalizationHomotopy : normalizationCylinder W ⟶ diagonalNerve W where
  app n := ↾fun x => changeEndpoints W x.1 x.2.toOrderHom
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    change changeEndpoints W ((diagonalNerve W).map f x.1) (f.unop ≫ x.2).toOrderHom =
      (diagonalNerve W).map f (changeEndpoints W x.1 x.2.toOrderHom)
    rfl

/-- Insert a constant interval coordinate into the simplicial cylinder. -/
def normalizationCylinderEndpoint (b : Fin 2) : diagonalNerve W ⟶ normalizationCylinder W where
  app n := ↾fun x => (x, n.unop.const ⦋1⦌ b)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private theorem changeEndpoints_const {n : ℕ} (x : ComposableArrows (wS W n) n) (b : Fin 2) :
    changeEndpoints W x (fun _ => b) = ((endpoint W b n).mapComposableArrows n).obj x := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply WideSubcategory.hom_ext
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  let a := (endIso W b).app ((x.obj i).obj.obj.obj p)
  let b' := (endIso W b).app ((x.obj j).obj.obj.obj p)
  change a.inv ≫ (x.map f).hom.hom.app p ≫ b'.hom =
    (endFunctor W b).map ((x.map f).hom.hom.app p)
  rw [← cancel_epi a.hom, Iso.hom_inv_id_assoc]
  exact (endIso W b).hom.naturality ((x.map f).hom.hom.app p)

theorem normalizationHomotopy_end (b : Fin 2) :
    normalizationCylinderEndpoint W b ≫ normalizationHomotopy W =
      Topology.bisimplicialDiagonal.map
        (exactDoubleNerve W W (endFunctor W b) (endFunctor_exact W b) (endFunctor_zero W b)) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  exact changeEndpoints_const W x b

theorem normalizationHomotopy_zero :
    normalizationCylinderEndpoint W 0 ≫ normalizationHomotopy W = 𝟙 (diagonalNerve W) := by
  rw [normalizationHomotopy_end]
  have e : endFunctor W 0 = 𝟭 C := ite_eq_left rfl
  generalize endFunctor_exact W 0 = h
  generalize endFunctor_zero W 0 = z
  revert h z
  rw [e]
  intro h z
  rw [show h = exactIdentity W from Subsingleton.elim _ _,
    show z = rfl from Subsingleton.elim _ _, exactDoubleNerve_id, CategoryTheory.Functor.map_id]

theorem normalizationHomotopy_one :
    normalizationCylinderEndpoint W 1 ≫ normalizationHomotopy W =
      Topology.bisimplicialDiagonal.map
        (exactDoubleNerve W W (normalizeZeros W) (SConstructionSpec.normalize_isExact W)
          (ite_eq_left W.zeroIsZero)) := by
  rw [normalizationHomotopy_end]
  have e : endFunctor W 1 = normalizeZeros W := ite_eq_right (by decide)
  generalize endFunctor_exact W 1 = h
  generalize endFunctor_zero W 1 = z
  revert h z
  rw [e]
  intro h z
  rfl

private def normalizationCylinderFst : normalizationCylinder W ⟶ diagonalNerve W where
  app _ := ↾Prod.fst
  naturality _ _ _ := rfl

private def normalizationCylinderSnd : normalizationCylinder W ⟶ SSet.stdSimplex.obj ⦋1⦌ where
  app _ := ↾fun x => SSet.stdSimplex.objEquiv.symm x.2
  naturality _ _ _ := rfl

private def diagonalVertex : (diagonalNerve W) _⦋0⦌ :=
  CategoryTheory.nerveEquiv.symm (⟨zeroFlag W 0⟩ : wS W 0)

private def normalizationCylinderBase :
    SSet.stdSimplex.obj ⦋1⦌ ⟶ normalizationCylinder W where
  app n := ↾fun x => ((SSet.const (diagonalVertex W)).app n x, SSet.stdSimplex.objEquiv x)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (ConcreteCategory.congr_hom ((SSet.const (diagonalVertex W)).naturality f) x)
      rfl

private lemma const_zero_diag (n : SimplexCategoryᵒᵖ) (x : (SSet.stdSimplex.obj ⦋1⦌).obj n) :
    (SSet.const (diagonalVertex W)).app n x =
      (CategoryTheory.Functor.const (Fin (n.unop.len + 1))).obj
        (⟨zeroFlag W n.unop.len⟩ : wS W n.unop.len) := rfl

theorem normalizationHomotopy_base :
    normalizationCylinderBase W ≫ normalizationHomotopy W = SSet.const (diagonalVertex W) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  change changeEndpoints W ((SSet.const (diagonalVertex W)).app n x) _ =
    (SSet.const (diagonalVertex W)).app n x
  rw [const_zero_diag]
  let X := (⟨zeroFlag W n.unop.len⟩ : wS W n.unop.len)
  have h (b : Fin 2) : (endpoint W b n.unop.len).obj X = X :=
    congrArg WideSubcategory.mk (SConstructionSpec.strictMap_zeroFlag W W _ _ _ _)
  refine CategoryTheory.Functor.ext (fun i => h _) (fun i j f => ?_)
  apply WideSubcategory.hom_ext
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext p
  let b := (SSet.stdSimplex.objEquiv x).toOrderHom i
  exact ((endFunctor_zero W b).symm ▸ W.zeroIsZero :
    IsZero ((endFunctor W b).obj W.zero)).eq_of_src _ _

/-- The canonical projection of the realized cylinder onto the ordinary product with the interval. -/
def normalizationPrismProjection :
    C(Topology.realization.obj (normalizationCylinder W), I × realizedS W) :=
  (⟨fun x => x.down, continuous_uliftDown⟩ : C(TopCat.I.{max u v}, I)).comp
    (SSet.stdSimplex.toTopObjIsoI.hom.hom.comp
      (Topology.realization.map (normalizationCylinderSnd W)).hom) |>.prodMk
    (Topology.realization.map (normalizationCylinderFst W)).hom


private def normalizationCylinderIso :
    normalizationCylinder W ≅ diagonalNerve W ⊗ Δ[1] where
  hom :=
    { app _ := ↾fun x => (x.1, SSet.stdSimplex.objEquiv.symm x.2)
      naturality _ _ _ := rfl }
  inv :=
    { app _ := ↾fun x => (x.1, SSet.stdSimplex.objEquiv x.2)
      naturality _ _ _ := rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext rfl (SSet.stdSimplex.objEquiv.{max u v} (n := ⦋1⦌) (m := n)
      |>.apply_symm_apply x.2)
  inv_hom_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext rfl (SSet.stdSimplex.objEquiv.{max u v} (n := ⦋1⦌) (m := n)
      |>.symm_apply_apply x.2)

private theorem normalizationPrismProjection_homeomorph :
    IsHomeomorph (normalizationPrismProjection W) := by
  let e := TopCat.homeoOfIso (Topology.realization.mapIso (normalizationCylinderIso W))
  let k := (RealizationCylinder.prismHomeo (diagonalNerve W)).trans
    (((Homeomorph.refl _).prodCongr Convexity.StdSimplex.homeomorphI).trans (Homeomorph.prodComm ..))
  apply isHomeomorph_iff_exists_homeomorph.mpr
  refine ⟨e.trans k, ?_⟩
  funext x
  have fst_eq : (normalizationCylinderIso W).hom ≫ fst (diagonalNerve W) Δ[1] =
      normalizationCylinderFst W := rfl
  have snd_eq : (normalizationCylinderIso W).hom ≫ snd (diagonalNerve W) Δ[1] =
      normalizationCylinderSnd W := rfl
  apply Prod.ext
  · change Convexity.StdSimplex.homeomorphI (⦋1⦌.toTopHomeo (Topology.realization.map
      (snd (diagonalNerve W) Δ[1]) (Topology.realization.map (normalizationCylinderIso W).hom x))) =
      (normalizationPrismProjection W x).1
    rw [← TopCat.comp_app (Topology.realization.map (normalizationCylinderIso W).hom)
      (Topology.realization.map (snd (diagonalNerve W) Δ[1])),
      ← CategoryTheory.Functor.map_comp, snd_eq]
    rfl
  · change Topology.realization.map (fst (diagonalNerve W) Δ[1])
        (Topology.realization.map (normalizationCylinderIso W).hom x) =
      Topology.realization.map (normalizationCylinderFst W) x
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, fst_eq]

private lemma realization_const_apply {X Y : SSet.{w}} (y : Y _⦋0⦌)
    (x : Topology.realization.obj X) :
    Topology.realization.map (SSet.const y) x = Topology.vertex y := by
  have h : (SSet.const y : X ⟶ Y) =
      SSet.const (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj ⦋0⦌))) ≫ SSet.yonedaEquiv.symm y := by
    rw [SSet.const_comp]
    exact congrArg SSet.const (SSet.yonedaEquiv_symm_app_id y).symm
  rw [h, CategoryTheory.Functor.map_comp]
  exact congrArg (fun z => Topology.realization.map (SSet.yonedaEquiv.symm y) z)
    (Subsingleton.elim _ _)

private def intervalValue (b : Fin 2) : I :=
  (SSet.stdSimplex.toTopObjIsoI.{w}.hom
    (Topology.vertex (SSet.stdSimplex.obj₀Equiv.symm b))).down

private lemma normalizationPrismProjection_end (b : Fin 2) (x : realizedS W) :
    normalizationPrismProjection W
      (Topology.realization.map (normalizationCylinderEndpoint W b) x) =
        (intervalValue.{max u v} b, x) := by
  apply Prod.ext
  · change (SSet.stdSimplex.toTopObjIsoI.hom (Topology.realization.map
      (normalizationCylinderSnd W)
      (Topology.realization.map (normalizationCylinderEndpoint W b) x))).down = _
    rw [← TopCat.comp_app (Topology.realization.map (normalizationCylinderEndpoint W b))
      (Topology.realization.map (normalizationCylinderSnd W)), ← CategoryTheory.Functor.map_comp]
    exact congrArg (fun z => (SSet.stdSimplex.toTopObjIsoI.{max u v}.hom z).down)
      (realization_const_apply (X := diagonalNerve W) (SSet.stdSimplex.obj₀Equiv.symm b) x)
  · change Topology.realization.map (normalizationCylinderFst W)
      (Topology.realization.map (normalizationCylinderEndpoint W b) x) = x
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp]
    rw [show normalizationCylinderEndpoint W b ≫ normalizationCylinderFst W = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id]
    rfl

private lemma normalizationPrismProjection_base (t : I) :
    normalizationPrismProjection W (Topology.realization.map (normalizationCylinderBase W)
      (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t))) = (t, realizedBasepoint W) := by
  apply Prod.ext
  · change (SSet.stdSimplex.toTopObjIsoI.hom (Topology.realization.map
      (normalizationCylinderSnd W) (Topology.realization.map (normalizationCylinderBase W)
        (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t))))).down = t
    rw [← TopCat.comp_app (Topology.realization.map (normalizationCylinderBase W))
      (Topology.realization.map (normalizationCylinderSnd W)), ← CategoryTheory.Functor.map_comp]
    have h : normalizationCylinderBase W ≫ normalizationCylinderSnd W = 𝟙 _ := by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      exact SSet.stdSimplex.objEquiv.left_inv
    rw [h, CategoryTheory.Functor.map_id]
    exact congrArg ULift.down (TopCat.inv_hom_id_apply _ _)
  · change Topology.realization.map (normalizationCylinderFst W)
      (Topology.realization.map (normalizationCylinderBase W)
        (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t))) = realizedBasepoint W
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp]
    exact realization_const_apply (Y := diagonalNerve W) (diagonalVertex W) _

end NormalizationCylinder

section LoopHomotopy

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- A homotopy fixed at the basepoint induces a homotopy on endpoint-fixed loops. -/
def loopHomotopy {f g : Topology.BasedMap x x}
    (H : ContinuousMap.HomotopyRel f.map g.map {x}) :
    ContinuousMap.HomotopyRel (Topology.loopMap f).map (Topology.loopMap g).map
      {Topology.loopBasepoint x} := by
  let φ (s : I × Topology.Loops x) : Topology.Loops x :=
    { toContinuousMap := ⟨fun t => H (s.1, s.2 t), by fun_prop⟩
      source' := by simpa only [Path.source] using (H.eq_fst s.1 (Set.mem_singleton x)).trans f.point
      target' := by simpa only [Path.target] using (H.eq_fst s.1 (Set.mem_singleton x)).trans f.point }
  have hφ : Continuous φ := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun a : (I × Topology.Loops x) × I => H (a.1.1, a.1.2 a.2))
    fun_prop
  exact ⟨⟨⟨φ, hφ⟩, fun p => by ext t; exact H.apply_zero _, fun p => by ext t; exact H.apply_one _⟩,
    fun t p hp => by
      have e := Set.mem_singleton_iff.mp hp
      subst p
      ext s
      exact H.eq_fst t (Set.mem_singleton x)⟩

end LoopHomotopy

/-- The map of an identity exact functor is the identity in the based homotopy category. -/
theorem KMap_id (W : WaldhausenStructure C) (h : IsExact W W (𝟭 C)) :
    ContinuousMap.HomotopicRel (KMap W W (𝟭 C) h).map (ContinuousMap.id _)
      {KBasepoint W} := by
  have prism := normalizationPrismProjection_homeomorph W
  obtain ⟨e, he⟩ := isHomeomorph_iff_exists_homeomorph.mp prism
  have inv (y : I × realizedS W) (z : Topology.realization.obj (normalizationCylinder W))
      (h : normalizationPrismProjection W z = y) : e.symm y = z := by
    exact e.symm_apply_eq.mpr ((congrFun he z).trans h).symm
  let p : Path (intervalValue.{max u v} 0) (intervalValue.{max u v} 1) :=
    ((JoinedIn.of_segment_subset ((convex_Icc (0 : ℝ) 1).segment_subset
      (intervalValue.{max u v} 0).2 (intervalValue.{max u v} 1).2)).joined_subtype).somePath
  let H : C(I × realizedS W, realizedS W) :=
    (Topology.realization.map (normalizationHomotopy W)).hom.comp
      ((⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp
        (p.toContinuousMap.prodMap (ContinuousMap.id _)))
  let f : Topology.BasedMap (realizedBasepoint W) (realizedBasepoint W) :=
    ⟨ContinuousMap.id _, rfl⟩
  let g : Topology.BasedMap (realizedBasepoint W) (realizedBasepoint W) :=
    SConstructionSpec.realizedMapStrict W W (normalizeZeros W)
      (SConstructionSpec.normalize_isExact W) (ite_eq_left W.zeroIsZero)
  have h₀ (x : realizedS W) : H (0, x) = f.map x := by
    change Topology.realization.map (normalizationHomotopy W) (e.symm (p 0, x)) = x
    rw [p.source, inv _ _ (normalizationPrismProjection_end W 0 x),
      ← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, normalizationHomotopy_zero,
      CategoryTheory.Functor.map_id]
    rfl
  have h₁ (x : realizedS W) : H (1, x) = g.map x := by
    change Topology.realization.map (normalizationHomotopy W) (e.symm (p 1, x)) = _
    rw [p.target, inv _ _ (normalizationPrismProjection_end W 1 x),
      ← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, normalizationHomotopy_one]
    rfl
  have hfixed (t : I) : H (t, realizedBasepoint W) = realizedBasepoint W := by
    change Topology.realization.map (normalizationHomotopy W)
      (e.symm (p t, realizedBasepoint W)) = _
    rw [inv _ _ (normalizationPrismProjection_base W (p t)),
      ← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, normalizationHomotopy_base]
    exact realization_const_apply (Y := diagonalNerve W) (diagonalVertex W) _
  have hfg : ContinuousMap.HomotopyRel f.map g.map {realizedBasepoint W} :=
    ⟨⟨H, h₀, h₁⟩, fun t x hx => (Set.mem_singleton_iff.mp hx).symm ▸ hfixed t⟩
  have hfid : (Topology.loopMap f).map = ContinuousMap.id _ := by
    ext p t
    rfl
  rw [← hfid]
  exact ⟨(loopHomotopy hfg).symm⟩

end KTheoryFoundations.Waldhausen
