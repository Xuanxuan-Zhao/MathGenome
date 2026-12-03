import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.AnodyneBaseChange
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Opposite
open scoped Simplicial unitInterval

universe u

namespace KTheoryFoundations.Homotopy.AnodyneBaseChange

open TopologyModelSpec (IsWeakEquivalence)

open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped MonoidalCategory SSet.modelCategoryQuillen
open HomotopicalAlgebra

open private changeBase changeBase_isPullback changeBase_isPushout weakEquivalence_of_homotopyInverse
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

private abbrev RealizedWeak {A B : SSet.{u}} (f : A ⟶ B) :=
  IsWeakEquivalence (SSet.toTop.map f).hom

private def cylinderEnd (D : SSet.{u}) (last : Bool) : D ⟶ D ⊗ Δ[1] :=
  if last then SSet.ι₁ else SSet.ι₀

@[reassoc] private theorem cylinderEnd_naturality {D E : SSet.{u}} (a : D ⟶ E) (k : Bool) :
    cylinderEnd D k ≫ (a ▷ Δ[1]) = a ≫ cylinderEnd E k := by
  cases k <;> simp [cylinderEnd]

private theorem endpoint_anodyne (i : Fin 2) : SSet.anodyneExtensions (SSet.stdSimplex.δ.{u} i) := by
  have he : SSet.horn.{u} 1 i.rev = SSet.stdSimplex.face {i}ᶜ := by
    apply le_antisymm
    · rw [SSet.horn_eq_iSup]
      apply iSup_le
      rintro ⟨j, hj⟩
      have h : j = i := by
        change j ≠ i.rev at hj
        fin_cases i <;> fin_cases j <;> first | rfl | exact (hj rfl).elim
      subst j
      exact le_rfl
    · exact SSet.face_le_horn _ _ (by fin_cases i <;> decide)
  have hh := SSet.anodyneExtensions.horn_ι (n := 1) i.rev
  rw [he] at hh
  rw [← SSet.stdSimplex.faceSingletonComplIso_hom_ι]
  exact SSet.anodyneExtensions.comp_mem _ _ (SSet.anodyneExtensions.of_isIso _) hh

private theorem cylinderEnd_anodyne (D : SSet.{u}) (k : Bool) :
    SSet.anodyneExtensions (cylinderEnd D k) := by
  let t : D ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let l : D ⟶ D ⊗ Δ[0] := CartesianMonoidalCategory.lift (𝟙 _) t
  have hl₀ : l ≫ fst D Δ[0] = 𝟙 D := by simp [l]
  have hl₁ : fst D Δ[0] ≫ l = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [l]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let : IsIso l := ⟨⟨fst D Δ[0], hl₀, hl₁⟩⟩
  let i : Fin 2 := if k then 0 else 1
  have hi : l ≫ (D ◁ SSet.stdSimplex.δ i) = cylinderEnd D k := by
    apply CartesianMonoidalCategory.hom_ext
    · cases k <;> simp [cylinderEnd, l]
    · cases k <;> simp [cylinderEnd, l, i, SSet.stdSimplex.δ_zero_eq_const,
        SSet.stdSimplex.δ_one_eq_const]
  rw [← hi]
  exact SSet.anodyneExtensions.comp_mem _ _ (SSet.anodyneExtensions.of_isIso _)
    ((endpoint_anodyne i).whiskerLeft D)

private theorem realizedCylinder_homotopic {U V : SSet.{u}} (h : U ⊗ Δ[1] ⟶ V)
    (k : Bool) {a b : U ⟶ V}
    (ha : cylinderEnd U k ≫ h = a) (hb : cylinderEnd U (!k) ≫ h = b) :
    (SSet.toTop.map a).hom.Homotopic (SSet.toTop.map b).hom := by
  cases k
  · exact Topology.simplicialCylinderHomotopy h ha hb
  · exact (Topology.simplicialCylinderHomotopy h hb ha).symm

/-- The base change of a homotopy inverse with compatible simplicial
homotopies is a weak equivalence along a Kan fibration. -/
private theorem weakChangeBase_of_cylinder {S E A B : SSet.{u}} (p : E ⟶ S) [Fibration p]
    (i : A ⟶ B) (g : B ⟶ S) (r : B ⟶ A) (k : Bool)
    (H : B ⊗ Δ[1] ⟶ B) (L : A ⊗ Δ[1] ⟶ A)
    (hH₀ : cylinderEnd B k ≫ H = 𝟙 B) (hH₁ : cylinderEnd B (!k) ≫ H = r ≫ i)
    (hL₀ : cylinderEnd A k ≫ L = 𝟙 A) (hL₁ : cylinderEnd A (!k) ≫ L = i ≫ r)
    (hHL : (i ▷ Δ[1]) ≫ H = L ≫ i) :
    RealizedWeak (changeBase p i (a := i ≫ g) (b := g) rfl) := by
  let U := pullback p (i ≫ g)
  let V := pullback p g
  let j : U ⟶ V := changeBase p i rfl
  let b : V ⟶ B := pullback.snd p g
  let a : U ⟶ A := pullback.snd p (i ≫ g)
  have hj : j ≫ b = a ≫ i := by simp [j, b, a, changeBase]
  let F : V ⊗ Δ[1] ⟶ B := (b ▷ Δ[1]) ≫ H
  have F₀ : cylinderEnd V k ≫ F = b := by
    simp only [F, cylinderEnd_naturality_assoc, hH₀, Category.comp_id]
  have F₁ : cylinderEnd V (!k) ≫ F = b ≫ r ≫ i := by
    simp only [F, cylinderEnd_naturality_assoc, hH₁]
  have hsq : (pullback.fst p g) ≫ p = cylinderEnd V k ≫ F ≫ g := by
    rw [← Category.assoc, F₀, pullback.condition]
  let sq : CommSq (pullback.fst p g) (cylinderEnd V k) p (F ≫ g) := ⟨hsq⟩
  have : HasLiftingProperty (cylinderEnd V k) p := (cylinderEnd_anodyne V k) p (by
    rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
  let K := sq.lift
  have K₀ : cylinderEnd V k ≫ K = pullback.fst p g := sq.fac_left
  have hK : K ≫ p = F ≫ g := sq.fac_right
  let s : V ⟶ U := pullback.lift (cylinderEnd V (!k) ≫ K) (b ≫ r) (by
    rw [Category.assoc, hK, ← Category.assoc, F₁]
    simp only [Category.assoc])
  let N : V ⊗ Δ[1] ⟶ V := pullback.lift K F hK
  have N₀ : cylinderEnd V k ≫ N = 𝟙 _ := by
    apply pullback.hom_ext
    · simp only [N, Category.assoc, pullback.lift_fst, K₀, Category.id_comp]
    · simpa only [N, Category.assoc, pullback.lift_snd, Category.id_comp] using F₀
  have N₁ : cylinderEnd V (!k) ≫ N = s ≫ j := by
    apply pullback.hom_ext
    · simp [N, s, j, changeBase]
    · simpa [N, s, j, changeBase, b] using F₁
  let G : U ⊗ Δ[1] ⟶ A := (a ▷ Δ[1]) ≫ L
  have hG : (j ▷ Δ[1]) ≫ F = G ≫ i := by
    change (j ▷ Δ[1]) ≫ (b ▷ Δ[1]) ≫ H = ((a ▷ Δ[1]) ≫ L) ≫ i
    rw [← Category.assoc, ← comp_whiskerRight, hj, comp_whiskerRight,
      Category.assoc, hHL, Category.assoc]
  let N' : U ⊗ Δ[1] ⟶ U := pullback.lift ((j ▷ Δ[1]) ≫ K) G (by
    rw [Category.assoc, hK, ← Category.assoc, hG, Category.assoc])
  have N'₀ : cylinderEnd U k ≫ N' = 𝟙 _ := by
    apply pullback.hom_ext
    · simp [N', cylinderEnd_naturality_assoc, K₀, j, changeBase]
    · simp [N', G, cylinderEnd_naturality_assoc, hL₀, a]
  have N'₁ : cylinderEnd U (!k) ≫ N' = j ≫ s := by
    apply pullback.hom_ext
    · simp [N', s, cylinderEnd_naturality_assoc]
    · simp only [N', s, Category.assoc, pullback.lift_snd]
      change cylinderEnd U (!k) ≫ (a ▷ Δ[1]) ≫ L = j ≫ b ≫ r
      rw [cylinderEnd_naturality_assoc, hL₁, ← Category.assoc j b, hj, Category.assoc]
  have hN := (realizedCylinder_homotopic N k N₀ N₁).symm
  have hN' := (realizedCylinder_homotopic N' k N'₀ N'₁).symm
  apply weakEquivalence_of_homotopyInverse (SSet.toTop.map j).hom
  refine ⟨(SSet.toTop.map s).hom, ?_, ?_⟩
  · rw [SSet.toTop.map_comp, SSet.toTop.map_id] at hN'
    exact hN'
  · rw [SSet.toTop.map_comp, SSet.toTop.map_id] at hN
    exact hN

private def hornMove {n : ℕ} (i : Fin (n + 2)) (last : Bool) (x : Fin (n + 2))
    (t : Fin 2) : Fin (n + 2) :=
  if last then (if t = 0 then min i x else x) else (if t = 0 then x else max i x)

private theorem hornMove_monotone {n : ℕ} (i : Fin (n + 2)) (last : Bool) :
    Monotone (fun p : Fin (n + 2) × Fin 2 ↦ hornMove i last p.1 p.2) := by
  rintro ⟨x, t⟩ ⟨y, s⟩ ⟨hxy, hts⟩
  change x ≤ y at hxy
  change t ≤ s at hts
  fin_cases t <;> fin_cases s <;> cases last <;> simp [hornMove] at *
  all_goals try exact hxy
  all_goals
    first
    | exact Or.inr hxy
    | exact (le_total x i).elim Or.inl (fun hxi ↦ Or.inr ⟨hxi.trans hxy, hxy⟩)

private theorem hornMove_eq_or_eq {n : ℕ} (i : Fin (n + 2)) (last : Bool) (x : Fin (n + 2))
    (t : Fin 2) : hornMove i last x t = i ∨ hornMove i last x t = x := by
  unfold hornMove
  split_ifs
  all_goals
    first
    | exact Or.inr rfl
    | exact (le_total i x).elim (fun h ↦ Or.inl (min_eq_left h))
        (fun h ↦ Or.inr (min_eq_right h))
    | exact (le_total i x).elim (fun h ↦ Or.inr (max_eq_right h))
        (fun h ↦ Or.inl (max_eq_left h))

private def hornCylinder {n : ℕ} (i : Fin (n + 2)) (last : Bool) :
    (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] where
  app m := by
    obtain ⟨⟨m⟩⟩ := m
    refine ↾fun x ↦ SSet.stdSimplex.objMk ⟨fun j ↦ hornMove i last (x.1 j) (x.2 j), ?_⟩
    intro j l h
    exact hornMove_monotone i last (a := (x.1 j, x.2 j)) (b := (x.1 l, x.2 l))
      ⟨(SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h,
        (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h⟩
  naturality := by rintro ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ f; rfl

private theorem hornCylinder_app {n m : ℕ} (i : Fin (n + 2)) (last : Bool)
    (x : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) _⦋m⦌) (j : Fin (m + 1)) :
    ((hornCylinder i last).app _ x) j = hornMove i last (x.1 j) (x.2 j) := rfl

private theorem hornCylinder_at_identity {n : ℕ} (i : Fin (n + 2)) (last : Bool) :
    cylinderEnd Δ[n + 1] last ≫ hornCylinder.{u} i last = 𝟙 _ := by
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.stdSimplex.ext
  intro j
  change ((hornCylinder i last).app _ ((cylinderEnd Δ[n + 1] last).app _ x)) j = x j
  rw [hornCylinder_app]
  cases last <;> simp [cylinderEnd, hornMove]

private theorem hornCylinder_retract_mem {n : ℕ} (i : Fin (n + 2)) (last : Bool)
    (hlt : last = true → i ≠ Fin.last (n + 1))
    (hgt : last = false → i ≠ 0)
    {m : ℕ} (x : (Δ[n + 1] : SSet.{u}) _⦋m⦌) :
    (cylinderEnd Δ[n + 1] (!last) ≫ hornCylinder i last).app _ x ∈ (Λ[n + 1, i]).obj _ := by
  apply (SSet.mem_horn_iff_notMem_range _ _).mpr
  cases last
  · refine ⟨0, (hgt rfl).symm, ?_⟩
    rintro ⟨j, hj⟩
    change ((hornCylinder i false).app _ (SSet.ι₁.app _ x)) j = 0 at hj
    have hj' : max i (x j) = 0 := hj
    exact hgt rfl (le_antisymm ((le_max_left _ _).trans_eq hj') (Fin.zero_le _))
  · refine ⟨Fin.last _, (hlt rfl).symm, ?_⟩
    rintro ⟨j, hj⟩
    change ((hornCylinder i true).app _ (SSet.ι₀.app _ x)) j = _ at hj
    have hj' : min i (x j) = Fin.last (n + 1) := hj
    exact hlt rfl (le_antisymm (Fin.le_last _) (hj'.symm.trans_le (min_le_left _ _)))

/-- Pulling a horn inclusion back along any Kan fibration gives a map
whose realization is a weak homotopy equivalence. -/
theorem pullback_horn_weakEquivalence {E S : SSet.{u}} (p : E ⟶ S) [Fibration p]
    (n : ℕ) (i : Fin (n + 2)) (g : Δ[n + 1] ⟶ S) :
    IsWeakEquivalence
      (SSet.toTop.map (changeBase p (Λ[n + 1, i]).ι (a := (Λ[n + 1, i]).ι ≫ g)
        (b := g) rfl)).hom := by
  let B : SSet.{u} := Δ[n + 1]
  let T := Λ[n + 1, i]
  let A : SSet.{u} := T
  let t : A ⟶ B := T.ι
  let k : Bool := decide (i ≠ Fin.last (n + 1))
  let H := hornCylinder.{u} i k
  have hH₀ : cylinderEnd B k ≫ H = 𝟙 B := hornCylinder_at_identity i k
  let R := cylinderEnd B (!k) ≫ H
  have hR : SSet.Subcomplex.range R ≤ T := by
    rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
    apply hornCylinder_retract_mem i k
    · exact of_decide_eq_true
    · intro hb
      have he := of_decide_eq_false hb
      have hv : i = Fin.last (n + 1) := Classical.not_not.mp he
      rw [hv]
      exact (Fin.last_pos' : (0 : Fin (n + 2)) < Fin.last (n + 1)).ne'
  let r := SSet.Subcomplex.lift R hR
  have hr : r ≫ t = cylinderEnd B (!k) ≫ H := by rfl
  let J := (t ▷ Δ[1]) ≫ H
  have hJ : SSet.Subcomplex.range J ≤ T := by
    rintro ⟨⟨m⟩⟩ _ ⟨⟨a, b⟩, rfl⟩
    obtain ⟨j, hj, hja⟩ := (SSet.mem_horn_iff_notMem_range a.val i).mp a.property
    apply (SSet.mem_horn_iff_notMem_range _ _).mpr
    refine ⟨j, hj, ?_⟩
    rintro ⟨l, hl⟩
    let x : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) _⦋m⦌ := (a.val, b)
    change ((hornCylinder i k).app _ x) l = j at hl
    have hl' : hornMove i k (a.val l) (b l) = j :=
      (hornCylinder_app i k x l).symm.trans hl
    rcases hornMove_eq_or_eq i k (a.val l) (b l) with h | h
    · exact hj (hl'.symm.trans h)
    · exact hja ⟨l, h.symm.trans hl'⟩
  let L := SSet.Subcomplex.lift J hJ
  have hL : L ≫ t = (t ▷ Δ[1]) ≫ H := by rfl
  have hL₀ : cylinderEnd A k ≫ L = 𝟙 A := by
    rw [← cancel_mono t, Category.assoc, hL, cylinderEnd_naturality_assoc, hH₀]
    simp
  have hL₁ : cylinderEnd A (!k) ≫ L = t ≫ r := by
    rw [← cancel_mono t, Category.assoc, hL, cylinderEnd_naturality_assoc,
      Category.assoc, hr]
  exact weakChangeBase_of_cylinder p t g r k H L hH₀ hr.symm hL₀ hL₁ hL.symm

private theorem pullback_horn_weakEquivalence_of_square {E S : SSet.{u}}
    (p : E ⟶ S) [Fibration p] {n : ℕ} (k : Fin (n + 2))
    {a : (Λ[n + 1, k] : SSet.{u}) ⟶ S} (b : Δ[n + 1] ⟶ S)
    (h : (Λ[n + 1, k]).ι ≫ b = a) :
    RealizedWeak (changeBase p (Λ[n + 1, k]).ι h) := by
  subst a
  exact pullback_horn_weakEquivalence p n k b

/-- The pullback of a single horn attachment along a Kan fibration realizes
to a weak homotopy equivalence. -/
theorem pullback_hornAttachment_weakEquivalence {E S C D : SSet.{u}} (p : E ⟶ S)
    [Fibration p] {n : ℕ} (k : Fin (n + 2)) {a : (Λ[n + 1, k] : SSet.{u}) ⟶ C}
    {d : Δ[n + 1] ⟶ D} {j : C ⟶ D} (Q : IsPushout (Λ[n + 1, k]).ι a d j)
    (g : D ⟶ S) :
    RealizedWeak (changeBase p j (a := j ≫ g) (b := g) rfl) := by
  let H := Λ[n + 1, k]
  have h : Mono (changeBase p H.ι (a := (H.ι ≫ d) ≫ g) (b := d ≫ g)
      (Category.assoc _ _ _).symm) :=
    (changeBase_isPullback p H.ι (Category.assoc H.ι d g).symm).mono_fst_of_mono
  exact Topology.realizationWeakEquivalenceOfPushoutMono (changeBase_isPushout p g Q)
    (pullback_horn_weakEquivalence_of_square p k (d ≫ g) (Category.assoc H.ι d g).symm)


open MorphismProperty

open private weak_comp weak_iso weak_cancel_left
  pullbackCofan pullbackCofan_isColimit
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

@[reassoc]
private lemma changeBase_comp {E S A B C : SSet.{u}} (p : E ⟶ S)
    {a : A ⟶ S} {b : B ⟶ S} {c : C ⟶ S} {f : A ⟶ B} {g : B ⟶ C}
    (hf : f ≫ b = a) (hg : g ≫ c = b) :
    changeBase p f hf ≫ changeBase p g hg =
      changeBase p (f ≫ g) (by rw [Category.assoc, hg, hf]) := by
  apply pullback.hom_ext <;> simp [changeBase, Category.assoc]

private lemma changeBase_id {E S A : SSet.{u}} (p : E ⟶ S) (a : A ⟶ S) :
    changeBase p (𝟙 A) (by simp : 𝟙 A ≫ a = a) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [changeBase]

/-- Maps over arbitrary simplicial bases whose base changes along the fixed map
`p` realize to weak equivalences. -/
private def BaseChangeWeak {E S : SSet.{u}} (p : E ⟶ S) : MorphismProperty SSet.{u} :=
  fun _ _ f ↦ ∀ g, RealizedWeak (changeBase p f (b := g) rfl)

private lemma changeBase_iso {E S A B : SSet.{u}} (p : E ⟶ S) {f : A ⟶ B} [IsIso f]
    {a : A ⟶ S} {b : B ⟶ S} (h : f ≫ b = a) : IsIso (changeBase p f h) :=
  (changeBase_isPullback p f h).isIso_fst_of_isIso

private lemma changeBase_weak_of_square {E S A B : SSet.{u}} {p : E ⟶ S} {f : A ⟶ B}
    (hf : BaseChangeWeak p f) {a : A ⟶ S} {b : B ⟶ S} (h : f ≫ b = a) :
    RealizedWeak (changeBase p f h) := by
  subst a
  exact hf b

private instance {E S : SSet.{u}} (p : E ⟶ S) : (BaseChangeWeak p).RespectsIso :=
  { precomp := by
      intro A B C i hi f hf g
      have : IsIso i := hi
      let h := (Category.assoc i f g).symm
      have := changeBase_iso p h
      change RealizedWeak (changeBase p (i ≫ f) (b := g) rfl)
      rw [← changeBase_comp p h (b := f ≫ g) rfl]
      exact weak_comp (weak_iso (asIso (changeBase p i h))) (hf g)
    postcomp := by
      intro A B C i hi f hf g
      have : IsIso i := hi
      let h := (Category.assoc f i g).symm
      have := changeBase_iso p (f := i) (b := g) rfl
      change RealizedWeak (changeBase p (f ≫ i) (b := g) rfl)
      rw [← changeBase_comp p h (b := i ≫ g) rfl]
      exact weak_comp (changeBase_weak_of_square hf h) (weak_iso (asIso (changeBase p i (b := g) rfl))) }

private lemma changeBase_coproduct_weak {E S : SSet.{u}} (p : E ⟶ S)
    {J : Type u} {A B : J → SSet.{u}} (f : ∀ j, A j ⟶ B j)
    (hf : ∀ j, BaseChangeWeak p (f j)) : BaseChangeWeak p (Limits.Sigma.map f) := by
  intro g
  let a := Limits.Sigma.map f ≫ g
  let d (j : J) := changeBase p (f j) (a := Sigma.ι A j ≫ a)
    (b := Sigma.ι B j ≫ g) (by simp [a, ← Category.assoc])
  let C := pullbackCofan_isColimit p a
  let D := pullbackCofan_isColimit p g
  let e : (∐ fun j ↦ pullback p (Sigma.ι A j ≫ a)) ≅ pullback p a :=
    (coproductIsCoproduct _).coconePointUniqueUpToIso C
  let e' : (∐ fun j ↦ pullback p (Sigma.ι B j ≫ g)) ≅ pullback p g :=
    (coproductIsCoproduct _).coconePointUniqueUpToIso D
  have w : e.hom ≫ changeBase p (Limits.Sigma.map f) (b := g) rfl =
      Limits.Sigma.map d ≫ e'.hom := by
    apply Sigma.hom_ext
    intro j
    have w₁ : Sigma.ι _ j ≫ e.hom = (pullbackCofan p a).inj j :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct _) C ⟨j⟩
    have w₂ : Sigma.ι _ j ≫ e'.hom = (pullbackCofan p g).inj j :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct _) D ⟨j⟩
    have w₃ : (pullbackCofan p a).inj j ≫ changeBase p (Limits.Sigma.map f) (b := g) rfl =
        d j ≫ (pullbackCofan p g).inj j := by
      apply pullback.hom_ext
      · simp [pullbackCofan, d, changeBase]
      · simp [pullbackCofan, d, changeBase, Category.assoc]
    have w₄ : Sigma.ι (fun j ↦ pullback p (Sigma.ι A j ≫ a)) j ≫
        (Limits.Sigma.map d ≫ e'.hom) = d j ≫ (pullbackCofan p g).inj j := by
      exact (Limits.Sigma.ι_map_assoc d j e'.hom).trans (congrArg (d j ≫ ·) w₂)
    have w₅ := congrArg (fun m ↦ m ≫ changeBase p (Limits.Sigma.map f) (b := g) rfl) w₁
    exact (Category.assoc _ _ _).symm.trans (w₅.trans (w₃.trans w₄.symm))
  have hd (j : J) : RealizedWeak (d j) := by
    exact changeBase_weak_of_square (hf j) _
  exact weak_cancel_left (weak_iso e)
    (w.symm ▸ weak_comp (Topology.realizationWeakEquivalenceOfCoproduct d hd) (weak_iso e'))

private lemma hornCoproduct_baseChange {E S : SSet.{u}} (p : E ⟶ S) [Fibration p] :
    coproducts.{u} SSet.modelCategoryQuillen.J ≤ BaseChangeWeak p := by
  have : (BaseChangeWeak p).IsStableUnderCoproducts.{u} :=
    ⟨fun J ↦ IsStableUnderCoproductsOfShape.mk (BaseChangeWeak p) J (by
      intro A B _ _ f hf
      exact changeBase_coproduct_weak p f hf)⟩
  refine (coproducts_le_iff (P := SSet.modelCategoryQuillen.J) (Q := BaseChangeWeak p)).mpr ?_
  intro A B f hf
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  exact pullback_horn_weakEquivalence p n i

private lemma hornAttachment_mono :
    (coproducts.{u} SSet.modelCategoryQuillen.J.{u}).pushouts ≤ monomorphisms _ :=
  pushouts_le_iff.mpr (coproducts_le_iff.mpr SSet.modelCategoryQuillen.J_le_monomorphisms)

private lemma hornAttachment_baseChange {E S : SSet.{u}} (p : E ⟶ S) [Fibration p] :
    (coproducts.{u} SSet.modelCategoryQuillen.J.{u}).pushouts ≤ BaseChangeWeak p := by
  rintro C D j ⟨A, B, t, a, d, ht, Q⟩ g
  have : Mono t := (coproducts_le_iff.mpr SSet.modelCategoryQuillen.J_le_monomorphisms) t ht
  have := (changeBase_isPullback p t (Category.assoc t d g).symm).mono_fst_of_mono
  apply Topology.realizationWeakEquivalenceOfPushoutMono (changeBase_isPushout p g Q.flip)
  exact changeBase_weak_of_square (hornCoproduct_baseChange p t ht) _

private lemma hornSequence_baseChange {E S A B : SSet.{u}} (p : E ⟶ S) [Fibration p]
    {f : A ⟶ B}
    (c : (coproducts.{u} SSet.modelCategoryQuillen.J.{u}).pushouts.TransfiniteCompositionOfShape ℕ f) :
    BaseChangeWeak p f := by
  intro g
  let start (n : ℕ) : A ⟶ c.F.obj n := c.isoBot.inv ≫ c.F.map (homOfLE (Nat.zero_le n))
  have stage_comm {m n : ℕ} (h : m ≤ n) :
      c.F.map (homOfLE h) ≫ c.incl.app n = c.incl.app m := by
    have w := c.incl.naturality (homOfLE h)
    change _ = c.incl.app m ≫ 𝟙 B at w
    exact w.trans (Category.comp_id _)
  have start_comm (n : ℕ) : start n ≫ c.incl.app n = f := by
    dsimp only [start]
    rw [Category.assoc, stage_comm (Nat.zero_le n)]
    exact c.fac
  let s (n : ℕ) := c.incl.app n ≫ g
  let fromSource (n : ℕ) := changeBase p (start n) (a := f ≫ g) (b := s n) (by
    rw [← Category.assoc, start_comm])
  let toTarget (n : ℕ) := changeBase p (c.incl.app n) (a := s n) (b := g) rfl
  let step {m n : ℕ} (h : m ≤ n) := changeBase p (c.F.map (homOfLE h))
    (a := s m) (b := s n) (by dsimp only [s]; rw [← Category.assoc, stage_comm h])
  let F₀ := changeBase p f (b := g) rfl
  have from_to (n : ℕ) : fromSource n ≫ toTarget n = F₀ := by
    simp only [fromSource, toTarget, F₀, changeBase_comp, start_comm]
  have step_to {m n : ℕ} (h : m ≤ n) : step h ≫ toTarget n = toTarget m := by
    simp only [step, toTarget, changeBase_comp, stage_comm h]
  have from_step (n : ℕ) :
      fromSource n ≫ step (Nat.le_succ n) = fromSource (n + 1) := by
    have h : start n ≫ c.F.map (homOfLE (Nat.le_succ n)) = start (n + 1) := by
      simp only [start, Category.assoc, ← Functor.map_comp]
      rfl
    simp only [fromSource, step, changeBase_comp, h]
  have from_weak (n : ℕ) : RealizedWeak (fromSource n) := by
    induction n with
    | zero =>
      have hi : IsIso (start 0) := by
        rw [show start 0 = c.isoBot.inv by simp [start]]
        infer_instance
      have := changeBase_iso p (f := start 0) (a := f ≫ g) (b := s 0)
        (by dsimp only [s]; rw [← Category.assoc, start_comm 0])
      exact weak_iso (asIso (fromSource 0))
    | succ n ih =>
      rw [← from_step n]
      apply weak_comp ih
      apply changeBase_weak_of_square (hornAttachment_baseChange p _ _)
      exact c.map_mem n (not_isMax_iff.mpr ⟨n + 1, Nat.lt_succ_self n⟩)
  have mono_incl (n : ℕ) : Mono (c.incl.app n) := by
    let : OrderBot (Set.Ici n) := Set.Ici.orderBot
    let d := (c.ofLE hornAttachment_mono).ici n
    exact transfiniteCompositionsOfShape_le (monomorphisms SSet.{u}) (Set.Ici n) _ (d.mem _)
  have mono_to (n : ℕ) : Mono (toTarget n) :=
    (changeBase_isPullback p (c.incl.app n) (b := g) rfl).mono_fst_of_mono
  let stage (n : ℕ) := SSet.Subcomplex.range (toTarget n)
  have stage_mono : Monotone stage := by
    intro m n h Δ x hx
    obtain ⟨y, rfl⟩ := hx
    refine ⟨(step h).app Δ y, ?_⟩
    exact CategoryTheory.congr_fun (congrArg (fun k ↦ NatTrans.app k Δ) (step_to h)) y
  have stage_cover (n : ℕ) (x : (pullback p g) _⦋n⦌) : ∃ k, x ∈ (stage k).obj _ := by
    let Δ := Opposite.op (SimplexCategory.mk n)
    let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj Δ
    let b := (pullback.snd p g).app Δ x
    let e := (pullback.fst p g).app Δ x
    obtain ⟨k, z, hz⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ev c.isColimit) b
    change (c.incl.app k).app Δ z = b at hz
    let Q := (IsPullback.of_hasPullback p (s k)).map ev
    have he : p.app Δ e = (s k).app Δ z := by
      change p.app Δ e = g.app Δ ((c.incl.app k).app Δ z)
      rw [hz]
      exact CategoryTheory.congr_fun (congrArg (fun k ↦ NatTrans.app k Δ) (pullback.condition (f := p) (g := g))) x
    obtain ⟨y, hy, hy'⟩ := ((Types.isPullback_iff _ _ _ _).mp Q).2.2 e z he
    change (pullback.fst p (s k)).app Δ y = e at hy
    change (pullback.snd p (s k)).app Δ y = z at hy'
    refine ⟨k, (y : (pullback p (s k)).obj Δ), ?_⟩
    apply ((Types.isPullback_iff _ _ _ _).mp ((IsPullback.of_hasPullback p g).map ev)).2.1
    constructor
    · change (pullback.fst p g).app Δ ((toTarget k).app Δ y) = e
      change (toTarget k ≫ pullback.fst p g).app Δ y = e
      simpa [toTarget, changeBase] using hy
    · change (pullback.snd p g).app Δ ((toTarget k).app Δ y) = b
      change (toTarget k ≫ pullback.snd p g).app Δ y = b
      simpa [toTarget, changeBase, hz] using congrArg ((c.incl.app k).app Δ) hy'
  let U := (⊤ : (pullback p (f ≫ g)).Subcomplex)
  let e := SSet.Subcomplex.topIso (pullback p (f ≫ g))
  let v (n : ℕ) : (U : SSet.{u}) ⟶ stage n :=
    e.hom ≫ fromSource n ≫ SSet.Subcomplex.toRange (toTarget n)
  apply Topology.realizationWeakEquivalenceOfStages F₀ (fun _ ↦ U) stage
    (fun _ _ _ ↦ le_rfl) stage_mono (fun _ _ ↦ ⟨0, trivial⟩) stage_cover v
  · intro n
    change e.hom ≫ F₀ = (e.hom ≫ fromSource n ≫ SSet.Subcomplex.toRange (toTarget n)) ≫
      (SSet.Subcomplex.range (toTarget n)).ι
    rw [Category.assoc, Category.assoc, SSet.Subcomplex.toRange_ι]
    exact congrArg (e.hom ≫ ·) (from_to n).symm
  · intro n
    exact weak_comp (weak_iso e) (weak_comp (from_weak n)
      (weak_iso (asIso (SSet.Subcomplex.toRange (toTarget n)))))

private lemma realizedWeak_of_retract {A B C D : SSet.{u}} {f : A ⟶ B} {g : C ⟶ D}
    (r : RetractArrow f g) (hg : RealizedWeak g) : RealizedWeak f := by
  let t := r.map SSet.toTop
  let F := SSet.toTop.map f
  let G := SSet.toTop.map g
  obtain ⟨v, ⟨L⟩, ⟨R⟩⟩ := Topology.realizationWhitehead G.hom hg
  let V := TopCat.ofHom v
  let U := t.i.right ≫ V ≫ t.r.left
  apply weakEquivalence_of_homotopyInverse F.hom
  refine ⟨U.hom, ⟨?_⟩, ⟨?_⟩⟩
  · refine ((ContinuousMap.Homotopy.refl t.r.left.hom).comp
      (L.compContinuousMap t.i.left.hom)).cast ?_ ?_
    · change (t.i.left ≫ (G ≫ V) ≫ t.r.left).hom = (F ≫ U).hom
      congr 1
      simpa only [Category.assoc, U] using congrArg (fun h ↦ h ≫ V ≫ t.r.left)
        (show t.i.left ≫ G = F ≫ t.i.right from t.i_w)
    · change (t.i.left ≫ 𝟙 _ ≫ t.r.left).hom = (𝟙 _ : SSet.toTop.obj A ⟶ _).hom
      rw [Category.id_comp, t.retract_left]
  · refine ((ContinuousMap.Homotopy.refl t.r.right.hom).comp
      (R.compContinuousMap t.i.right.hom)).cast ?_ ?_
    · change (t.i.right ≫ (V ≫ G) ≫ t.r.right).hom = (U ≫ F).hom
      congr 1
      simpa only [U, Category.assoc] using congrArg (fun h ↦ t.i.right ≫ V ≫ h)
        (show t.r.left ≫ F = G ≫ t.r.right from t.r_w).symm
    · change (t.i.right ≫ 𝟙 _ ≫ t.r.right).hom = (𝟙 _ : SSet.toTop.obj B ⟶ _).hom
      rw [Category.id_comp, t.retract_right]

private lemma changeBase_weak_of_retract {E S A B C D : SSet.{u}} (p : E ⟶ S)
    {f : A ⟶ B} {g : C ⟶ D} (r : RetractArrow f g) (hg : BaseChangeWeak p g) :
    BaseChangeWeak p f := by
  intro b
  let d := r.r.right ≫ b
  let a := f ≫ b
  let c := g ≫ d
  have hbr : r.r.right ≫ b = d := rfl
  have har : r.r.left ≫ a = c := by
    simp only [a, c, d, r.r_w_assoc]
  have hbi : r.i.right ≫ d = b := by simp [d]
  have hai : r.i.left ≫ c = a := by simp [c, a, r.i_w_assoc, hbi]
  let F := changeBase p f (a := a) (b := b) rfl
  let G := changeBase p g (a := c) (b := d) rfl
  have t : RetractArrow F G := by
    refine ⟨Arrow.homMk (changeBase p r.i.left hai) (changeBase p r.i.right hbi) ?_,
      Arrow.homMk (changeBase p r.r.left har) (changeBase p r.r.right hbr) ?_, ?_⟩
    · change changeBase p r.i.left hai ≫ G = F ≫ changeBase p r.i.right hbi
      simp only [F, G, changeBase_comp, r.i_w]
    · change changeBase p r.r.left har ≫ F = G ≫ changeBase p r.r.right hbr
      simp only [F, G, changeBase_comp, r.r_w]
    · apply Arrow.hom_ext
      · change changeBase p r.i.left hai ≫ changeBase p r.r.left har = 𝟙 _
        simp only [changeBase_comp, r.retract_left]
        exact changeBase_id p a
      · change changeBase p r.i.right hbi ≫ changeBase p r.r.right hbr = 𝟙 _
        simp only [changeBase_comp, r.retract_right]
        exact changeBase_id p b
  exact realizedWeak_of_retract t (hg d)

private lemma anodyne_baseChange_weak {E S A B : SSet.{u}} (p : E ⟶ S) [Fibration p]
    {f : A ⟶ B} (hf : SSet.anodyneExtensions f) : BaseChangeWeak p f := by
  rw [SSet.anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape] at hf
  obtain ⟨C, D, g, r, ⟨c⟩⟩ := hf
  exact changeBase_weak_of_retract p r (hornSequence_baseChange p c)

/-- Pulling back an anodyne extension along a Kan fibration yields a weak
homotopy equivalence on geometric realizations. -/
theorem pullback_weakEquivalence : AnodyneBaseChangeSpec.pullbackWeakEquivalence.{u} := by
  intro P X E Y j k i p _ hi Q
  let e := Q.flip.isoIsPullback _ _ (IsPullback.of_hasPullback p i)
  let a := changeBase p i (a := i) (b := 𝟙 Y) (Category.comp_id i)
  let b := pullback.fst p (𝟙 Y)
  have h : e.hom ≫ a ≫ b = k := by
    rw [show a ≫ b = pullback.fst p i by simp [a, b, changeBase]]
    exact Q.flip.isoIsPullback_hom_fst _ _ _
  rw [← h]
  exact weak_comp (weak_iso e) (weak_comp
    (changeBase_weak_of_square (anodyne_baseChange_weak p hi) (Category.comp_id i))
    (weak_iso (asIso b)))

end KTheoryFoundations.Homotopy.AnodyneBaseChange
