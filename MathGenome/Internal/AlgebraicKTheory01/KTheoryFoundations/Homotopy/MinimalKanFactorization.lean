import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.MinimalKanFactorization
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Minimal Kan factorization

Choose a maximal subcomplex that contains at most one simplex in each
fiberwise relative homotopy class. Prisms ending in that subcomplex form a
simplicial set whose evaluation at the starting point lifts against every
boundary inclusion. This gives a fiberwise deformation retraction. Two prisms
with the same side and start can be compared by a triangle horn, which gives
exact lifts against boundary inclusions for the retraction itself.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HomotopicalAlgebra Opposite
open scoped Simplicial
open SSet.modelCategoryQuillen

universe u

namespace KTheoryFoundations.MinimalKanFactorization

abbrev FiberwiseMinimal := @MinimalKanFactorizationSpec.fiberwiseMinimal

private lemma fillPrism {X T E B : SSet.{u}} (A : X.Subcomplex) (D : T.Subcomplex)
    (ha : SSet.anodyneExtensions D.ι) (p : E ⟶ B) [Fibration p]
    (side : (A : SSet) ⊗ T ⟶ E) (face : X ⊗ (D : SSet) ⟶ E) (b : X ⊗ T ⟶ B)
    (h : A.ι ▷ (D : SSet) ≫ face = (A : SSet) ◁ D.ι ≫ side)
    (hs : side ≫ p = A.ι ▷ T ≫ b) (hf : face ≫ p = X ◁ D.ι ≫ b) :
    ∃ H : X ⊗ T ⟶ E, A.ι ▷ T ≫ H = side ∧ X ◁ D.ι ≫ H = face ∧ H ≫ p = b := by
  let sq := SSet.Subcomplex.unionProd.isPushout A D
  let a := sq.desc face side h
  have c : CommSq a (A.unionProd D).ι p b := ⟨by
    apply sq.hom_ext
    · simp [a, hf]
    · simp [a, hs]⟩
  let : HasLiftingProperty (A.unionProd D).ι p :=
    SSet.anodyneExtensions_unionProd_ι A D ha p ((HomotopicalAlgebra.fibration_iff p).1 inferInstance)
  refine ⟨c.lift, ?_, ?_, c.fac_right⟩
  · have w := SSet.Subcomplex.unionProd.ι₂_ι A D
    rw [← w, Category.assoc, c.fac_left]
    exact sq.inr_desc _ _ _
  · have w := SSet.Subcomplex.unionProd.ι₁_ι A D
    rw [← w, Category.assoc, c.fac_left]
    exact sq.inl_desc _ _ _

private lemma fillEnd {X E B : SSet.{u}} (A : X.Subcomplex) (p : E ⟶ B) [Fibration p]
    (k : Fin 2) (v : X ⟶ E) (side : (A : SSet) ⊗ Δ[1] ⟶ E) (b : X ⟶ B)
    (h : (A : SSet) ◁ SSet.stdSimplex.δ (k) ≫ side = fst (A : SSet) Δ[0] ≫ A.ι ≫ v)
    (hs : side ≫ p = fst (A : SSet) Δ[1] ≫ A.ι ≫ b) (hv : v ≫ p = b) :
    ∃ H : X ⊗ Δ[1] ⟶ E, A.ι ▷ Δ[1] ≫ H = side ∧
      X ◁ SSet.stdSimplex.δ k ≫ H = fst X Δ[0] ≫ v ∧ H ≫ p = fst X Δ[1] ≫ b := by
  let j : Fin 2 := if k = 0 then 1 else 0
  have ne : k ≠ j := by fin_cases k <;> decide
  let D : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, j]
  let e : Δ[0] ⟶ (D : SSet.{u}) := SSet.horn.ι j k ne
  have he : e ≫ D.ι = SSet.stdSimplex.δ k := SSet.horn.ι_ι j k ne
  have : Epi e := by
    constructor
    intro Z f g hfg
    apply SSet.horn.hom_ext'
    intro l hl
    have : l = k := by
      revert hl
      fin_cases k <;> fin_cases l <;> decide
    subst l
    exact hfg
  have : Mono e := mono_of_mono_fac he
  have : IsIso e := isIso_of_mono_of_epi e
  have h' : A.ι ▷ (D : SSet) ≫ fst X (D : SSet) ≫ v =
      (A : SSet) ◁ D.ι ≫ side := by
    rw [← cancel_epi ((A : SSet) ◁ e)]
    simpa [← whiskerLeft_comp_assoc, he, whiskerRight_fst_assoc] using h.symm
  obtain ⟨H, hH, hD, hp⟩ :=
    fillPrism A D (SSet.anodyneExtensions.horn_ι j) p side (fst X (D : SSet) ≫ v)
      (fst X Δ[1] ≫ b) h' (by simpa using hs) (by simp [hv])
  refine ⟨H, hH, ?_, hp⟩
  have hh := congrArg (fun f => (X ◁ e) ≫ f) hD
  simpa [← whiskerLeft_comp_assoc, he] using hh

private lemma endpoint_zero {X E : SSet.{u}} {H : X ⊗ Δ[1] ⟶ E} {v : X ⟶ E}
    (h : X ◁ SSet.stdSimplex.δ (1 : Fin 2) ≫ H = fst X Δ[0] ≫ v) :
    SSet.ι₀ ≫ H = v := by
  have hh := congrArg (fun f => lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X) ≫ f) h
  simpa [SSet.ι₀, SSet.stdSimplex.δ_one_eq_const, ← Category.assoc, comp_lift,
    whiskerLeft_fst, whiskerLeft_snd, SSet.comp_const] using hh

private lemma endpoint_one {X E : SSet.{u}} {H : X ⊗ Δ[1] ⟶ E} {v : X ⟶ E}
    (h : X ◁ SSet.stdSimplex.δ (0 : Fin 2) ≫ H = fst X Δ[0] ≫ v) :
    SSet.ι₁ ≫ H = v := by
  have hh := congrArg (fun f => lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X) ≫ f) h
  simpa [SSet.ι₁, SSet.stdSimplex.δ_zero_eq_const, ← Category.assoc, comp_lift,
    whiskerLeft_fst, whiskerLeft_snd, SSet.comp_const] using hh

private lemma whisker_zero (X : SSet.{u}) :
    X ◁ SSet.stdSimplex.δ (1 : Fin 2) = fst X Δ[0] ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [SSet.stdSimplex.δ_one_eq_const, SSet.comp_const]

private lemma whisker_one (X : SSet.{u}) :
    X ◁ SSet.stdSimplex.δ (0 : Fin 2) = fst X Δ[0] ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]

private lemma end_face_epi (X : SSet.{u}) : Epi (fst X Δ[0]) := by
  exact epi_of_epi_fac (h := 𝟙 X) (lift_fst (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X))

private lemma triangle {E B X : SSet.{u}} (A : X.Subcomplex) (p : E ⟶ B) [Fibration p]
    (i : Fin 3) {a₁ a₂ : Δ[0] ⟶ (Δ[1] : SSet.{u})}
    {b₁ b₂ : Δ[1] ⟶ (Λ[2, i] : SSet.{u})} (sq : IsPushout a₁ a₂ b₁ b₂)
    (f g : X ⊗ Δ[1] ⟶ E) (s : (A : SSet) ⊗ Δ[2] ⟶ E) (b : X ⟶ B)
    (hfg : X ◁ a₁ ≫ f = X ◁ a₂ ≫ g)
    (hf : A.ι ▷ Δ[1] ≫ f = (A : SSet) ◁ (b₁ ≫ Λ[2, i].ι) ≫ s)
    (hg : A.ι ▷ Δ[1] ≫ g = (A : SSet) ◁ (b₂ ≫ Λ[2, i].ι) ≫ s)
    (hfp : f ≫ p = fst X Δ[1] ≫ b) (hgp : g ≫ p = fst X Δ[1] ≫ b)
    (hsp : s ≫ p = fst (A : SSet) Δ[2] ≫ A.ι ≫ b) :
    ∃ T : X ⊗ Δ[2] ⟶ E, X ◁ (b₁ ≫ Λ[2, i].ι) ≫ T = f ∧
      X ◁ (b₂ ≫ Λ[2, i].ι) ≫ T = g ∧ A.ι ▷ Δ[2] ≫ T = s ∧
      T ≫ p = fst X Δ[2] ≫ b := by
  let sqX := sq.map (tensorLeft X)
  let sqA := sq.map (tensorLeft (A : SSet))
  let v := sqX.desc f g hfg
  have hvf : X ◁ b₁ ≫ v = f := sqX.inl_desc _ _ _
  have hvg : X ◁ b₂ ≫ v = g := sqX.inr_desc _ _ _
  have hv : A.ι ▷ (Λ[2, i] : SSet) ≫ v = (A : SSet) ◁ Λ[2, i].ι ≫ s := by
    apply sqA.hom_ext
    · change (A : SSet) ◁ b₁ ≫ A.ι ▷ (Λ[2, i] : SSet) ≫ v = (A : SSet) ◁ b₁ ≫ (A : SSet) ◁ Λ[2, i].ι ≫ s
      rw [whisker_exchange_assoc, hvf, ← whiskerLeft_comp_assoc]
      exact hf
    · change (A : SSet) ◁ b₂ ≫ A.ι ▷ (Λ[2, i] : SSet) ≫ v = (A : SSet) ◁ b₂ ≫ (A : SSet) ◁ Λ[2, i].ι ≫ s
      rw [whisker_exchange_assoc, hvg, ← whiskerLeft_comp_assoc]
      exact hg
  have hbp : v ≫ p = X ◁ Λ[2, i].ι ≫ fst X Δ[2] ≫ b := by
    apply sqX.hom_ext
    · change X ◁ b₁ ≫ v ≫ p = _
      rw [reassoc_of% hvf, hfp]
      simp
    · change X ◁ b₂ ≫ v ≫ p = _
      rw [reassoc_of% hvg, hgp]
      simp
  obtain ⟨T, hTs, hTv, hTp⟩ :=
    fillPrism A Λ[2, i] (SSet.anodyneExtensions.horn_ι i) p s v (fst X Δ[2] ≫ b)
      hv (by simpa using hsp) hbp
  exact ⟨T, by rw [whiskerLeft_comp_assoc, hTv, hvf],
    by rw [whiskerLeft_comp_assoc, hTv, hvg], hTs, hTp⟩

private lemma collapse_first :
    SSet.stdSimplex.{u}.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) = 𝟙 _ := by
  exact SSet.stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))

private lemma collapse_diagonal :
    SSet.stdSimplex.{u}.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) = 𝟙 _ := by
  exact SSet.stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))

private lemma collapse_last :
    SSet.stdSimplex.{u}.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
      SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
  exact SSet.stdSimplex.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)

private lemma triangle_endpoint {X E : SSet.{u}} {f g : X ⊗ Δ[1] ⟶ E} (T : X ⊗ Δ[2] ⟶ E)
    (h : X ◁ SSet.stdSimplex.δ (2 : Fin 3) ≫ T = f)
    (k : X ◁ SSet.stdSimplex.δ (1 : Fin 3) ≫ T = g) :
    SSet.ι₁ ≫ (X ◁ SSet.stdSimplex.δ (0 : Fin 3) ≫ T) = SSet.ι₁ ≫ g ∧
      SSet.ι₀ ≫ (X ◁ SSet.stdSimplex.δ (0 : Fin 3) ≫ T) = SSet.ι₁ ≫ f := by
  have : Epi (fst X Δ[0]) := end_face_epi X
  constructor <;> apply (cancel_epi (fst X Δ[0])).mp
  · simp only [← (reassoc_of% whisker_one X), ← k]
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
    congr 2
  · simp only [← (reassoc_of% whisker_zero X), ← (reassoc_of% whisker_one X), ← h]
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
    congr 2
    exact SSet.stdSimplex.δ_comp_δ' (i := (0 : Fin 2)) (j := (2 : Fin 3)) (by decide) |>.symm

private lemma comparePrisms {E B X : SSet.{u}} (A : X.Subcomplex) (p : E ⟶ B) [Fibration p]
    (f g : X ⊗ Δ[1] ⟶ E) (s : (A : SSet) ⊗ Δ[1] ⟶ E) (b : X ⟶ B)
    (hfg : SSet.ι₀ ≫ f = SSet.ι₀ ≫ g)
    (hf : A.ι ▷ Δ[1] ≫ f = s) (hg : A.ι ▷ Δ[1] ≫ g = s)
    (hfp : f ≫ p = fst X Δ[1] ≫ b) (hgp : g ≫ p = fst X Δ[1] ≫ b) :
    ∃ H : X ⊗ Δ[1] ⟶ E, SSet.ι₀ ≫ H = SSet.ι₁ ≫ f ∧ SSet.ι₁ ≫ H = SSet.ι₁ ≫ g ∧
      A.ι ▷ Δ[1] ≫ H = fst (A : SSet) Δ[1] ≫ A.ι ≫ SSet.ι₁ ≫ f ∧
      H ≫ p = fst X Δ[1] ≫ b := by
  let c : Δ[2] ⟶ (Δ[1] : SSet.{u}) := SSet.stdSimplex.σ (1 : Fin 2)
  have hs : s ≫ p = fst (A : SSet) Δ[1] ≫ A.ι ≫ b := by
    rw [← hf, Category.assoc, hfp, whiskerRight_fst_assoc]
  obtain ⟨T, hT₁, hT₂, hTs, hTp⟩ :=
    triangle A p 0 SSet.horn₂₀.isPushout f g ((A : SSet) ◁ c ≫ s) b
      (by simp only [whisker_zero, Category.assoc, hfg])
      (by simpa [← whiskerLeft_comp_assoc, c, collapse_first] using hf)
      (by simpa [← whiskerLeft_comp_assoc, c, collapse_diagonal] using hg)
      hfp hgp (by simp [hs])
  have hT₁' : X ◁ SSet.stdSimplex.δ (2 : Fin 3) ≫ T = f := by simpa using hT₁
  have hT₂' : X ◁ SSet.stdSimplex.δ (1 : Fin 3) ≫ T = g := by simpa using hT₂
  obtain ⟨e₁, e₀⟩ := triangle_endpoint T hT₁' hT₂'
  refine ⟨X ◁ SSet.stdSimplex.δ (0 : Fin 3) ≫ T, e₀, e₁, ?_, by simp [hTp]⟩
  rw [← whisker_exchange_assoc, hTs, ← whiskerLeft_comp_assoc]
  dsimp only [c]
  rw [collapse_last,
    whiskerLeft_comp_assoc, whisker_one, Category.assoc, whiskerLeft_fst_assoc, ← hf,
    SSet.ι₁_comp_assoc]

private def Relative {E B : SSet.{u}} (p : E ⟶ B) {n : ℕ}
    (x y : Δ[n] ⟶ E) : Prop :=
  ∃ H : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ E,
    SSet.ι₀ ≫ H = x ∧ SSet.ι₁ ≫ H = y ∧
    ∂Δ[n].ι ▷ Δ[1] ≫ H = fst (∂Δ[n] : SSet.{u}) Δ[1] ≫ ∂Δ[n].ι ≫ x ∧
    H ≫ p = fst Δ[n] Δ[1] ≫ x ≫ p

private lemma Relative.boundary {E B : SSet.{u}} {p : E ⟶ B} {n : ℕ}
    {x y : Δ[n] ⟶ E} (h : Relative p x y) : ∂Δ[n].ι ≫ x = ∂Δ[n].ι ≫ y := by
  obtain ⟨H, _, hy, hH, _⟩ := h
  rw [← hy, ← SSet.ι₁_comp_assoc, hH]
  simp

private lemma Relative.base {E B : SSet.{u}} {p : E ⟶ B} {n : ℕ}
    {x y : Δ[n] ⟶ E} (h : Relative p x y) : x ≫ p = y ≫ p := by
  obtain ⟨H, _, hy, _, hH⟩ := h
  rw [← hy, Category.assoc, hH]
  simp

private lemma Relative.refl {E B : SSet.{u}} (p : E ⟶ B) {n : ℕ} (x : Δ[n] ⟶ E) :
    Relative p x x := ⟨fst _ _ ≫ x, by simp, by simp, by simp, by simp⟩

private lemma Relative.symm {E B : SSet.{u}} {p : E ⟶ B} [Fibration p] {n : ℕ}
    {x y : Δ[n] ⟶ E} (h : Relative p x y) : Relative p y x := by
  have hp := h.base
  obtain ⟨H, hx, hy, hs, hH⟩ := h
  obtain ⟨K, hk₀, hk₁, hk, hkp⟩ :=
    comparePrisms ∂Δ[n] p H (fst Δ[n] Δ[1] ≫ x)
      (fst (∂Δ[n] : SSet.{u}) Δ[1] ≫ ∂Δ[n].ι ≫ x) (x ≫ p)
      (by simpa using hx) hs (by simp) hH (by simp)
  exact ⟨K, hk₀.trans hy, by simpa using hk₁, by simpa [hy] using hk, by simpa [hp] using hkp⟩

private lemma δ_eq_of_boundary {E : SSet.{u}} {n : ℕ} {x y : Δ[n + 1] ⟶ E}
    (h : ∂Δ[n + 1].ι ≫ x = ∂Δ[n + 1].ι ≫ y) (i : Fin (n + 2)) :
    E.δ i (SSet.yonedaEquiv x) = E.δ i (SSet.yonedaEquiv y) := by
  simpa only [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.boundary.ι_ι_assoc] using
    congrArg (fun f => SSet.yonedaEquiv (SSet.boundary.ι i ≫ f)) h

private lemma degenerate_eq_of_faces {E : SSet.{u}} {n : ℕ} {x y : E _⦋n⦌}
    (hx : x ∈ E.degenerate n) (hy : y ∈ E.degenerate n)
    (h : ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm y) : x = y := by
  cases n with
  | zero => simp at hx
  | succ n =>
    have hf (i : Fin (n + 2)) : E.δ i x = E.δ i y := by
      simpa using δ_eq_of_boundary h i
    simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range] at hx hy
    obtain ⟨i, a, rfl⟩ := hx
    obtain ⟨j, b, rfl⟩ := hy
    suffices go : ∀ (x y : E _⦋n⦌) (i j : Fin (n + 1)), i ≤ j →
        (∀ k : Fin (n + 2), E.δ k (E.σ i x) = E.δ k (E.σ j y)) →
          E.σ i x = E.σ j y by
      rcases le_total i j with hij | hji
      · exact go a b i j hij hf
      · exact (go b a j i hji (fun k => (hf k).symm)).symm
    intro a b i j hij h
    rcases eq_or_lt_of_le hij with rfl | hij
    · have hab : a = b := by simpa using h i.succ
      rw [hab]
    · cases n with
      | zero => omega
      | succ n =>
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hij)
        obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hij)
        have hij' : i ≤ j := by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hij
          exact Nat.le_of_lt_succ hij
        have ha : a = E.σ j (E.δ i.castSucc b) := by
          have hh := h i.castSucc.castSucc
          rw [← ConcreteCategory.comp_apply, SimplicialObject.δ_comp_σ_self] at hh
          rw [← ConcreteCategory.comp_apply, SimplicialObject.δ_comp_σ_of_le E (by
            simpa using hij')] at hh
          exact hh
        have hab : E.σ i.castSucc a = E.σ j.succ (E.σ i (E.δ i.castSucc b)) := by
          rw [ha, ← ConcreteCategory.comp_apply, SimplicialObject.σ_comp_σ E hij']
          rfl
        have hb : E.σ i (E.δ i.castSucc b) = b := by simpa [hab] using h j.succ.succ
        rw [hab, hb]

/-- Simplices in the subcomplex are already determined by relative homotopies
in the ambient simplicial set. -/
private def Rigid {E B : SSet.{u}} (p : E ⟶ B) (A : E.Subcomplex) : Prop :=
  ∀ {n : ℕ} {x y : Δ[n] ⟶ E}, SSet.yonedaEquiv x ∈ A.obj _ →
    SSet.yonedaEquiv y ∈ A.obj _ → Relative p x y → x = y

private lemma maximalRigid {E B : SSet.{u}} (p : E ⟶ B) :
    ∃ A : E.Subcomplex, Rigid p A ∧ ∀ C : E.Subcomplex, Rigid p C → A ≤ C → C ≤ A := by
  classical
  have hc' : ∀ chain ⊆ {A : E.Subcomplex | Rigid p A}, IsChain (· ≤ ·) chain →
      ∃ A ∈ {A : E.Subcomplex | Rigid p A}, ∀ C ∈ chain, C ≤ A := by
    intro chain hc hchain
    refine ⟨sSup chain, ?_, fun C hC => le_sSup hC⟩
    intro n x y hx hy hxy
    rw [Subfunctor.sSup_obj] at hx hy
    change _ ∈ ⋃₀ _ at hx
    change _ ∈ ⋃₀ _ at hy
    rw [Set.mem_sUnion] at hx hy
    obtain ⟨_, ⟨Ax, hAx, rfl⟩, hx⟩ := hx
    obtain ⟨_, ⟨Ay, hAy, rfl⟩, hy⟩ := hy
    rcases hchain.total hAx hAy with h | h
    · exact hc hAy (h _ hx) hy hxy
    · exact hc hAx hx (h _ hy) hxy
  obtain ⟨A, hA, hm⟩ := zorn_le₀ _ hc'
  exact ⟨A, hA, fun _ hC hAC => hm hC hAC⟩

private lemma degenerate_mem_of_boundary {E : SSet.{u}} (A : E.Subcomplex)
    {n : ℕ} {x : Δ[n] ⟶ E} (hx : SSet.yonedaEquiv x ∈ E.degenerate n)
    (hb : SSet.Subcomplex.range (∂Δ[n].ι ≫ x) ≤ A) :
    SSet.yonedaEquiv x ∈ A.obj _ := by
  cases n with
  | zero => simp at hx
  | succ n =>
    simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨i, y, hy⟩ := hx
    have hdy : SSet.yonedaEquiv (SSet.stdSimplex.δ i.succ ≫ x) = y := by
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ← hy, ← ConcreteCategory.comp_apply]
      simp
    have hy' : y ∈ A.obj (op ⦋n⦌) := by
      rw [← hdy]
      apply hb _
      refine ⟨(SSet.boundary.ι i.succ).app _ (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))), ?_⟩
      have h : SSet.boundary.ι i.succ ≫ ∂Δ[n + 1].ι ≫ x = SSet.stdSimplex.δ i.succ ≫ x := by simp
      exact congrArg (fun f => SSet.yonedaEquiv f) h
    rw [← hy]
    exact A.map (SimplexCategory.σ i).op hy'

private lemma adjoining {E : SSet.{u}} (A : E.Subcomplex)
    {n : ℕ} (x : Δ[n] ⟶ E)
    (hb : SSet.Subcomplex.range (∂Δ[n].ι ≫ x) ≤ A)
    {d : ℕ} (y : E _⦋d⦌)
    (hy : y ∈ (A ⊔ SSet.Subcomplex.range x).obj _) (hyA : y ∉ A.obj _) :
    ∃ (f : ⦋d⦌ ⟶ ⦋n⦌), Epi f ∧ E.map f.op (SSet.yonedaEquiv x) = y := by
  have h : y ∈ (SSet.Subcomplex.range x).obj _ := hy.resolve_left hyA
  rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.mem_ofSimplex_obj_iff] at h
  obtain ⟨f, hf⟩ := h
  refine ⟨f, ?_, hf⟩
  by_contra he
  have hm : SSet.stdSimplex.objEquiv.symm f ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj _ := by
    simpa [SSet.boundary, SimplexCategory.epi_iff_surjective] using! he
  apply hyA (hb _ ⟨⟨_, hm⟩, ?_⟩)
  change x.app _ (SSet.stdSimplex.objEquiv.symm f) = y
  rw [← Equiv.symm_apply_apply SSet.yonedaEquiv x, SSet.yonedaEquiv_symm_app_objEquiv_symm]
  exact hf

/-- Adjoining a simplex with boundary in the subcomplex contributes only
that simplex in its degree and degeneracies in higher degrees. -/
private lemma realizesClass {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    (A : E.Subcomplex) (hA : Rigid p A)
    (hmax : ∀ C : E.Subcomplex, Rigid p C → A ≤ C → C ≤ A)
    {n : ℕ} (x : Δ[n] ⟶ E) (hb : SSet.Subcomplex.range (∂Δ[n].ι ≫ x) ≤ A) :
    ∃ y : Δ[n] ⟶ E, SSet.yonedaEquiv y ∈ A.obj _ ∧ Relative p x y := by
  classical
  by_contra! hn
  let C := A ⊔ SSet.Subcomplex.range x
  have hnew {d : ℕ} (y : Δ[d] ⟶ E) (hy : SSet.yonedaEquiv y ∈ C.obj _)
      (hyA : SSet.yonedaEquiv y ∉ A.obj _) :
      n ≤ d ∧ (∀ e : d = n, e ▸ y = x) ∧ (n < d → SSet.yonedaEquiv y ∈ E.degenerate d) := by
    obtain ⟨f, hf, hfy⟩ := adjoining A x hb _ hy hyA
    let : Epi f := hf
    refine ⟨SimplexCategory.len_le_of_epi f, ?_, ?_⟩
    · intro e
      subst d
      rw [SimplexCategory.eq_id_of_epi f, op_id, E.map_id, ConcreteCategory.id_apply] at hfy
      exact SSet.yonedaEquiv.injective hfy.symm
    · intro hd
      exact (E.mem_degenerate_iff _).2 ⟨n, hd, f, hf, _, hfy⟩
  have hC : Rigid p C := by
    intro d y z hy hz h
    by_cases h₁ : SSet.yonedaEquiv y ∈ A.obj _
    · by_cases h₂ : SSet.yonedaEquiv z ∈ A.obj _
      · exact hA h₁ h₂ h
      · obtain ⟨hd, he, hg⟩ := hnew z hz h₂
        rcases eq_or_lt_of_le hd with rfl | hd
        · have hz' : z = x := he rfl
          subst z
          exact (hn y h₁ h.symm).elim
        · have ha : SSet.Subcomplex.range (∂Δ[d].ι ≫ z) ≤ A := by
            rw [← h.boundary, SSet.Subcomplex.range_comp, SSet.Subcomplex.image_le_iff]
            intro m w hw
            exact (SSet.Subcomplex.ofSimplex_le_iff _ _).2 h₁ _
              (by rw [← SSet.Subcomplex.range_eq_ofSimplex]; exact ⟨_, rfl⟩)
          exact (h₂ (degenerate_mem_of_boundary A (hg hd) ha)).elim
    · obtain ⟨hd, he, hg⟩ := hnew y hy h₁
      by_cases h₂ : SSet.yonedaEquiv z ∈ A.obj _
      · rcases eq_or_lt_of_le hd with rfl | hd
        · have hy' : y = x := he rfl
          subst y
          exact (hn z h₂ h).elim
        · have ha : SSet.Subcomplex.range (∂Δ[d].ι ≫ y) ≤ A := by
            rw [h.boundary, SSet.Subcomplex.range_comp, SSet.Subcomplex.image_le_iff]
            intro m w hw
            exact (SSet.Subcomplex.ofSimplex_le_iff _ _).2 h₂ _
              (by rw [← SSet.Subcomplex.range_eq_ofSimplex]; exact ⟨_, rfl⟩)
          exact (h₁ (degenerate_mem_of_boundary A (hg hd) ha)).elim
      · obtain ⟨_, he', hg'⟩ := hnew z hz h₂
        rcases eq_or_lt_of_le hd with rfl | hd
        · exact (he rfl).trans (he' rfl).symm
        · apply SSet.yonedaEquiv.injective
          apply degenerate_eq_of_faces (hg hd) (hg' hd)
          simpa using h.boundary
  have hm : SSet.yonedaEquiv x ∈ A.obj _ := hmax C hC le_sup_left _
    ((le_sup_right : SSet.Subcomplex.range x ≤ C) _
      (by rw [SSet.Subcomplex.range_eq_ofSimplex]; exact SSet.Subcomplex.mem_ofSimplex_obj _))
  exact hn x hm (Relative.refl p x)

private lemma joinPrisms {E B X : SSet.{u}} (A : X.Subcomplex) (p : E ⟶ B) [Fibration p]
    (f g : X ⊗ Δ[1] ⟶ E) (s : (A : SSet) ⊗ Δ[1] ⟶ E) (b : X ⟶ B)
    (hfg : SSet.ι₁ ≫ f = SSet.ι₀ ≫ g)
    (hf : A.ι ▷ Δ[1] ≫ f = s)
    (hg : A.ι ▷ Δ[1] ≫ g = fst (A : SSet) Δ[1] ≫ A.ι ≫ SSet.ι₁ ≫ f)
    (hfp : f ≫ p = fst X Δ[1] ≫ b) (hgp : g ≫ p = fst X Δ[1] ≫ b) :
    ∃ H : X ⊗ Δ[1] ⟶ E, SSet.ι₀ ≫ H = SSet.ι₀ ≫ f ∧ SSet.ι₁ ≫ H = SSet.ι₁ ≫ g ∧
      A.ι ▷ Δ[1] ≫ H = s ∧ H ≫ p = fst X Δ[1] ≫ b := by
  let c : Δ[2] ⟶ (Δ[1] : SSet.{u}) := SSet.stdSimplex.σ (1 : Fin 2)
  have hs : s ≫ p = fst (A : SSet) Δ[1] ≫ A.ι ≫ b := by
    rw [← hf, Category.assoc, hfp, whiskerRight_fst_assoc]
  obtain ⟨T, hT₁, hT₂, hTs, hTp⟩ :=
    triangle A p 1 SSet.horn₂₁.isPushout f g ((A : SSet) ◁ c ≫ s) b
      (by simp only [whisker_one, whisker_zero, Category.assoc, hfg])
      (by simpa [← whiskerLeft_comp_assoc, c, collapse_first] using hf)
      (by rw [SSet.horn.ι_ι, ← whiskerLeft_comp_assoc]
          dsimp only [c]
          rw [collapse_last, whiskerLeft_comp_assoc, whisker_one, Category.assoc,
            whiskerLeft_fst_assoc, ← hf, SSet.ι₁_comp_assoc, hg])
      hfp hgp (by simp [hs])
  have hT₁' : X ◁ SSet.stdSimplex.δ (2 : Fin 3) ≫ T = f := by simpa using hT₁
  have hT₂' : X ◁ SSet.stdSimplex.δ (0 : Fin 3) ≫ T = g := by simpa using hT₂
  have : Epi (fst X Δ[0]) := end_face_epi X
  refine ⟨X ◁ SSet.stdSimplex.δ (1 : Fin 3) ≫ T, ?_, ?_, ?_, by simp [hTp]⟩
  · apply (cancel_epi (fst X Δ[0])).mp
    simp only [← (reassoc_of% whisker_zero X), ← hT₁']
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
    congr 2
    exact SSet.stdSimplex.δ_comp_δ_self (i := (1 : Fin 2))
  · apply (cancel_epi (fst X Δ[0])).mp
    simp only [← (reassoc_of% whisker_one X), ← hT₂']
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
    congr 2
  · rw [← whisker_exchange_assoc, hTs, ← whiskerLeft_comp_assoc]
    simp [c, collapse_diagonal]

private def pathMap {X E : SSet.{u}} (f : X ⟶ (ihom (Δ[1] : SSet.{u})).obj E) :
    X ⊗ Δ[1] ⟶ E := (β_ X Δ[1]).hom ≫ uncurry f

private def pathCurry {X E : SSet.{u}} (f : X ⊗ Δ[1] ⟶ E) :
    X ⟶ (ihom (Δ[1] : SSet.{u})).obj E := curry ((β_ X Δ[1]).inv ≫ f)

@[simp] private lemma pathMap_curry {X E : SSet.{u}} (H : X ⊗ Δ[1] ⟶ E) :
    pathMap (pathCurry H) = H := by simp [pathMap, pathCurry]

private lemma pathMap_injective {X E : SSet.{u}} :
    Function.Injective (@pathMap X E) := fun _ _ h =>
  uncurry_injective ((cancel_epi (β_ X Δ[1]).hom).mp h)

@[simp] private lemma pathMap_pre {W X E : SSet.{u}} (f : W ⟶ X)
    (g : X ⟶ (ihom (Δ[1] : SSet.{u})).obj E) :
    pathMap (f ≫ g) = f ▷ Δ[1] ≫ pathMap g := by
  rw [pathMap, pathMap, uncurry_natural_left, ← BraidedCategory.braiding_naturality_left_assoc]

@[simp high] private lemma pathMap_post {X E B : SSet.{u}}
    (f : X ⟶ (ihom (Δ[1] : SSet.{u})).obj E) (p : E ⟶ B) :
    pathMap (f ≫ (ihom (Δ[1] : SSet.{u})).map p) = pathMap f ≫ p := by
  simp [pathMap, uncurry_natural_right]

private abbrev Paths (E : SSet.{u}) : SSet.{u} := (ihom (Δ[1] : SSet.{u})).obj E

private def start (E : SSet.{u}) : Paths E ⟶ E := SSet.ι₀ ≫ pathMap (𝟙 (Paths E))
private def finish (E : SSet.{u}) : Paths E ⟶ E := SSet.ι₁ ≫ pathMap (𝟙 (Paths E))
private def constant (E : SSet.{u}) : E ⟶ Paths E := pathCurry (fst E Δ[1])

@[simp] private lemma comp_start {X E : SSet.{u}} (f : X ⟶ Paths E) :
    f ≫ start E = SSet.ι₀ ≫ pathMap f := by
  have h := pathMap_pre f (𝟙 (Paths E))
  rw [Category.comp_id] at h
  rw [start, h, SSet.ι₀_comp_assoc]

@[simp] private lemma comp_finish {X E : SSet.{u}} (f : X ⟶ Paths E) :
    f ≫ finish E = SSet.ι₁ ≫ pathMap f := by
  have h := pathMap_pre f (𝟙 (Paths E))
  rw [Category.comp_id] at h
  rw [finish, h, SSet.ι₁_comp_assoc]

private def pathConditions {E B : SSet.{u}} (p : E ⟶ B) : Paths E ⟶ Paths B ⊗ E :=
  lift ((ihom (Δ[1] : SSet.{u})).map p) (finish E)

private def endpointConditions {E B : SSet.{u}} (_p : E ⟶ B) (A : E.Subcomplex) :
    B ⊗ (A : SSet) ⟶ Paths B ⊗ E :=
  lift (fst B (A : SSet) ≫ constant B) (snd B (A : SSet) ≫ A.ι)

/-- Prisms in the total space with constant base and a terminal endpoint in
the chosen subcomplex. -/
private abbrev EndingPaths {E B : SSet.{u}} (p : E ⟶ B) (A : E.Subcomplex) :=
  pullback (pathConditions p) (endpointConditions p A)

private def pathProjection {E B : SSet.{u}} (p : E ⟶ B) (A : E.Subcomplex) :
    EndingPaths p A ⟶ E := pullback.fst _ _ ≫ start E

private def pathTarget {E B : SSet.{u}} (p : E ⟶ B) (A : E.Subcomplex) :
    EndingPaths p A ⟶ (A : SSet) := pullback.snd _ _ ≫ snd _ _

private def universalPrism {E B : SSet.{u}} (p : E ⟶ B) (A : E.Subcomplex) :
    EndingPaths p A ⊗ Δ[1] ⟶ E := pathMap (pullback.fst _ _)

private lemma prism_start {E B : SSet.{u}} (p : E ⟶ B) (A : E.Subcomplex) :
    SSet.ι₀ ≫ universalPrism p A = pathProjection p A := (comp_start _).symm

private lemma prism_finish {E B : SSet.{u}} (p : E ⟶ B) (A : E.Subcomplex) :
    SSet.ι₁ ≫ universalPrism p A = pathTarget p A ≫ A.ι := by
  calc
    SSet.ι₁ ≫ universalPrism p A =
        pullback.fst (pathConditions p) (endpointConditions p A) ≫ finish E :=
      (comp_finish _).symm
    _ = pathTarget p A ≫ A.ι := by
      have h := pullback.condition (f := pathConditions p) (g := endpointConditions p A) =≫
        snd (Paths B) E
      simp only [Category.assoc, pathConditions, endpointConditions, lift_snd] at h
      exact h

private lemma prism_base_aux {E B : SSet.{u}} (p : E ⟶ B) (A : E.Subcomplex) :
    universalPrism p A ≫ p = fst _ _ ≫ pullback.snd (pathConditions p) (endpointConditions p A) ≫
      fst B (A : SSet) := by
  have hp : pullback.fst (pathConditions p) (endpointConditions p A) ≫ (ihom (Δ[1] : SSet.{u})).map p =
      pullback.snd (pathConditions p) (endpointConditions p A) ≫ fst B (A : SSet) ≫ constant B := by
    simpa [pathConditions, endpointConditions] using
      pullback.condition (f := pathConditions p) (g := endpointConditions p A) =≫ fst (Paths B) E
  have h := congrArg pathMap hp
  rw [pathMap_post] at h
  simpa only [pathMap_pre, constant, pathMap_curry, whiskerRight_fst_assoc,
    whiskerRight_fst, Category.assoc, universalPrism] using h

private lemma prism_base {E B : SSet.{u}} (p : E ⟶ B) (A : E.Subcomplex) :
    universalPrism p A ≫ p = fst _ _ ≫ pathProjection p A ≫ p := by
  have he := SSet.ι₀ ≫= prism_base_aux p A
  simp only [reassoc_of% prism_start, SSet.ι₀_fst_assoc] at he
  rw [prism_base_aux, he]

private def classifyPrism {E B X : SSet.{u}} (p : E ⟶ B) (A : E.Subcomplex)
    (H : X ⊗ Δ[1] ⟶ E) (a : X ⟶ (A : SSet))
    (he : SSet.ι₁ ≫ H = a ≫ A.ι) (hp : H ≫ p = fst X Δ[1] ≫ SSet.ι₀ ≫ H ≫ p) :
    X ⟶ EndingPaths p A :=
  pullback.lift (pathCurry H) (lift (SSet.ι₀ ≫ H ≫ p) a) (by
    apply CartesianMonoidalCategory.hom_ext
    · apply pathMap_injective
      simp only [pathConditions, endpointConditions, Category.assoc, lift_fst_assoc, lift_fst]
      rw [pathMap_post, pathMap_curry]
      rw [← Category.assoc, ← Category.assoc, pathMap_pre, constant, pathMap_curry,
        whiskerRight_fst]
      simpa only [Category.assoc] using hp
    · simpa [pathConditions, endpointConditions] using he)

@[simp] private lemma classifyPrism_prism {E B X : SSet.{u}} (p : E ⟶ B) (A : E.Subcomplex)
    (H : X ⊗ Δ[1] ⟶ E) (a : X ⟶ (A : SSet)) (he hp) :
    classifyPrism p A H a he hp ▷ Δ[1] ≫ universalPrism p A = H := by
  rw [universalPrism, ← pathMap_pre]
  simp [classifyPrism]

@[simp] private lemma classifyPrism_project {E B X : SSet.{u}} (p : E ⟶ B) (A : E.Subcomplex)
    (H : X ⊗ Δ[1] ⟶ E) (a : X ⟶ (A : SSet)) (he hp) :
    classifyPrism p A H a he hp ≫ pathProjection p A = SSet.ι₀ ≫ H := by
  rw [pathProjection, ← Category.assoc, classifyPrism, pullback.lift_fst]
  simp

private lemma prism_ext {E B X : SSet.{u}} (p : E ⟶ B) (A : E.Subcomplex)
    (f g : X ⟶ EndingPaths p A) (h : f ▷ Δ[1] ≫ universalPrism p A =
      g ▷ Δ[1] ≫ universalPrism p A) : f = g := by
  apply pullback.hom_ext
  · apply pathMap_injective
    simpa only [pathMap_pre, universalPrism] using h
  · apply CartesianMonoidalCategory.hom_ext
    · have hh := SSet.ι₀ ≫= (h =≫ p)
      simp only [Category.assoc, prism_base_aux, whiskerRight_fst_assoc, SSet.ι₀_fst_assoc] at hh
      simpa only [Category.assoc] using hh
    · apply (cancel_mono A.ι).mp
      have hh := SSet.ι₁ ≫= h
      simp only [SSet.ι₁_comp_assoc, prism_finish, pathTarget, Category.assoc] at hh
      simpa only [Category.assoc] using hh

/-- Lift the side and the starting simplex first, then move the terminal
endpoint to the representative of its relative homotopy class. -/
private lemma boundary_endingPaths {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    (A : E.Subcomplex) (hA : Rigid p A)
    (hmax : ∀ C : E.Subcomplex, Rigid p C → A ≤ C → C ≤ A) (n : ℕ) :
    HasLiftingProperty ∂Δ[n].ι (pathProjection p A) := by
  constructor
  intro z x sq
  let D : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  let s := z ▷ Δ[1] ≫ universalPrism p A
  have h₀ : SSet.ι₀ ≫ s = D.ι ≫ x := by
    simp only [s, D, SSet.ι₀_comp_assoc, prism_start, sq.w]
  have h₁ : SSet.ι₁ ≫ s = z ≫ pathTarget p A ≫ A.ι := by
    simp only [s, SSet.ι₁_comp_assoc, prism_finish]
  have hsp : s ≫ p = fst (D : SSet) Δ[1] ≫ D.ι ≫ x ≫ p := by
    simp only [s, D, Category.assoc, prism_base, whiskerRight_fst_assoc, sq.w_assoc]
  obtain ⟨F, hFs, hF₀, hFp⟩ := fillEnd D p 1 x s (x ≫ p)
    (by rw [whisker_zero, Category.assoc, h₀]) hsp rfl
  have hFx := endpoint_zero hF₀
  let y₀ : Δ[n] ⟶ E := SSet.ι₁ ≫ F
  have hy₀ : D.ι ≫ y₀ = z ≫ pathTarget p A ≫ A.ι := by
    change D.ι ≫ SSet.ι₁ ≫ F = _
    rw [← SSet.ι₁_comp_assoc, hFs, h₁]
  have hb : SSet.Subcomplex.range (D.ι ≫ y₀) ≤ A := by
    rw [hy₀]
    rintro m _ ⟨t, rfl⟩
    exact Subtype.prop ((z ≫ pathTarget p A).app m t)
  obtain ⟨y, hy, G, hG₀, hG₁, hGs, hGp⟩ := realizesClass p A hA hmax y₀ hb
  have hy₀p : y₀ ≫ p = x ≫ p := by
    simp [y₀, hFp]
  obtain ⟨H, hH₀, hH₁, hHs, hHp⟩ := joinPrisms D p F G s (x ≫ p)
    hG₀.symm hFs hGs hFp (by rw [← hy₀p]; exact hGp)
  have hyr : SSet.Subcomplex.range y ≤ A := by
    rwa [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
  let a := SSet.Subcomplex.lift y hyr
  have hHx : SSet.ι₀ ≫ H = x := hH₀.trans hFx
  let l := classifyPrism p A H a (by simpa [a, hG₁] using hH₁)
    (by simpa only [reassoc_of% hHx] using hHp)
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · apply prism_ext p A
    change (D.ι ≫ l) ▷ Δ[1] ≫ universalPrism p A = s
    rw [comp_whiskerRight_assoc]
    simpa only [l, classifyPrism_prism] using hHs
  · simpa only [l, classifyPrism_project] using hHx

/-- Lift backward from the prescribed terminal simplex. Comparing this prism
with the deformation prism identifies the retraction of its starting point. -/
private lemma retraction_rlp {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    (A : E.Subcomplex) (hA : Rigid p A) (r : E ⟶ (A : SSet)) (H : E ⊗ Δ[1] ⟶ E)
    (hr : r ≫ A.ι ≫ p = p) (h₀ : SSet.ι₀ ≫ H = 𝟙 E)
    (h₁ : SSet.ι₁ ≫ H = r ≫ A.ι) (hp : H ≫ p = fst E Δ[1] ≫ p) :
    (MorphismProperty.monomorphisms SSet).rlp r := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  constructor
  intro u v sq
  let D : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  let s := u ▷ Δ[1] ≫ H
  have hs₀ : SSet.ι₀ ≫ s = u := by simp [s, h₀]
  have hs₁ : SSet.ι₁ ≫ s = D.ι ≫ v ≫ A.ι := by
    simp only [s, D, SSet.ι₁_comp_assoc, h₁, sq.w_assoc]
  have hsp : s ≫ p = fst (D : SSet) Δ[1] ≫ D.ι ≫ v ≫ A.ι ≫ p := by
    simp only [s, D, Category.assoc, hp, whiskerRight_fst_assoc, ← sq.w_assoc, hr]
  obtain ⟨G, hGs, hG₁, hGp⟩ := fillEnd D p 0 (v ≫ A.ι) s (v ≫ A.ι ≫ p)
    (by rw [whisker_one, Category.assoc, hs₁]) hsp (by simp)
  have hGv := endpoint_one hG₁
  let w : Δ[n] ⟶ E := SSet.ι₀ ≫ G
  have hwu : D.ι ≫ w = u := by
    change D.ι ≫ SSet.ι₀ ≫ G = _
    rw [← SSet.ι₀_comp_assoc, hGs, hs₀]
  have hwp : w ≫ p = v ≫ A.ι ≫ p := by simp [w, hGp]
  let F := w ▷ Δ[1] ≫ H
  have hF₀ : SSet.ι₀ ≫ F = w := by simp [F, h₀]
  have hF₁ : SSet.ι₁ ≫ F = w ≫ r ≫ A.ι := by simp [F, h₁]
  have hFs : D.ι ▷ Δ[1] ≫ F = s := by simp [F, s, ← comp_whiskerRight_assoc, hwu]
  have hFp : F ≫ p = fst Δ[n] Δ[1] ≫ v ≫ A.ι ≫ p := by simp [F, hp, hwp]
  obtain ⟨K, hK₀, hK₁, hKs, hKp⟩ := comparePrisms D p F G s (v ≫ A.ι ≫ p)
    (hF₀.trans rfl) hFs hGs hFp hGp
  have hrel : Relative p (w ≫ r ≫ A.ι) (v ≫ A.ι) := by
    refine ⟨K, hK₀.trans hF₁, hK₁.trans hGv, ?_, ?_⟩
    · rwa [hF₁] at hKs
    · simpa [hr, hwp] using hKp
  have eq : w ≫ r ≫ A.ι = v ≫ A.ι := by
    apply hA _ _ hrel
    · rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      exact Subtype.prop _
    · rw [SSet.yonedaEquiv_comp]
      exact Subtype.prop _
  exact ⟨⟨⟨w, hwu, (cancel_mono A.ι).mp (by simpa only [Category.assoc] using eq)⟩⟩⟩

/-- A Kan fibration retracts fiberwise onto a minimal Kan fibration, with a
retraction that lifts against all monomorphisms. -/
theorem minimalKanFactorization : MinimalKanFactorizationSpec.minimalKanFactorization.{u} := by
  intro E B p hp
  obtain ⟨A, hA, hmax⟩ := maximalRigid p
  have hl : (MorphismProperty.monomorphisms SSet).rlp (pathProjection p A) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact boundary_endingPaths p A hA hmax n
  let H₀ : (A : SSet) ⊗ Δ[1] ⟶ E := fst (A : SSet) Δ[1] ≫ A.ι
  let a := classifyPrism p A H₀ (𝟙 (A : SSet)) (by simp [H₀]) (by simp [H₀])
  have hs : CommSq a A.ι (pathProjection p A) (𝟙 E) := ⟨by simp [a, H₀]⟩
  let : HasLiftingProperty A.ι (pathProjection p A) := hl _ inferInstance
  let L := hs.lift
  let r := L ≫ pathTarget p A
  let q := A.ι ≫ p
  let H := L ▷ Δ[1] ≫ universalPrism p A
  have h₀ : SSet.ι₀ ≫ H = 𝟙 E := by simp [H, prism_start, L, hs.fac_right]
  have h₁ : SSet.ι₁ ≫ H = r ≫ A.ι := by simp [H, prism_finish, r, Category.assoc]
  have hb : H ≫ p = fst E Δ[1] ≫ p := by simp [H, prism_base, L]
  have hr : r ≫ q = p := by
    simpa [reassoc_of% h₁, q, Category.assoc] using SSet.ι₁ ≫= hb
  have hri : A.ι ≫ r = 𝟙 _ := by
    apply (cancel_mono A.ι).mp
    have hh : A.ι ▷ Δ[1] ≫ H = H₀ := by
      change A.ι ▷ Δ[1] ≫ L ▷ Δ[1] ≫ universalPrism p A = H₀
      rw [← comp_whiskerRight_assoc]
      change (A.ι ≫ hs.lift) ▷ Δ[1] ≫ universalPrism p A = H₀
      rw [hs.fac_left]
      simp [a]
    have hh' := SSet.ι₁ ≫= hh
    simpa [SSet.ι₁_comp_assoc, h₁, H₀, Category.assoc] using hh'
  refine ⟨A, r, q, hr, ?_, ?_, retraction_rlp p A hA r H hr h₀ h₁ hb⟩
  · rw [SSet.modelCategoryQuillen.fibration_iff]
    intro X Y i hi
    constructor
    intro f g sq
    have : HasLiftingProperty i p := (SSet.modelCategoryQuillen.fibration_iff p).mp hp i hi
    have sq' : CommSq (f ≫ A.ι) i p g := ⟨by simpa [q, Category.assoc] using sq.w⟩
    exact ⟨⟨⟨sq'.lift ≫ r, by simp [sq'.fac_left_assoc, hri], by simp [Category.assoc, hr, sq'.fac_right]⟩⟩⟩
  · intro n K hK h
    apply (cancel_mono A.ι).mp
    simp only [Category.assoc]
    have hk : Relative p (SSet.ι₀ ≫ K ≫ A.ι) (SSet.ι₁ ≫ K ≫ A.ι) := by
      refine ⟨K ≫ A.ι, rfl, rfl, ?_, ?_⟩
      · simpa only [Category.assoc] using h =≫ A.ι
      · exact hK
    apply hA _ _ hk
    · exact Subtype.prop _
    · exact Subtype.prop _

end KTheoryFoundations.MinimalKanFactorization
