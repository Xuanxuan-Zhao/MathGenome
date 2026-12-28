import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.RightIso
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.EdgeCategory

open CategoryTheory SSet Specs.JointFoundations.FND08
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08
universe u
namespace IsoProof
variable {X Y : SSet.{u}} (p : X ⟶ Y) {x y : X _⦋0⦌}

lemma fill {n : ℕ} {i : Fin (n+2)}
    (hp : HasLiftingProperty (HornInclusion (n+1) i) p)
    (a : (Λ[n+1,i] : SSet) ⟶ X) (t : Y _⦋n+1⦌)
    (h : ∀ j (hj : j ≠ i), horn.ι i j hj ≫ a ≫ p = yonedaEquiv.symm (Y.δ j t)) :
    ∃ s : X _⦋n+1⦌, p.app _ s = t ∧
      ∀ j (hj : j ≠ i), yonedaEquiv.symm (X.δ j s) = horn.ι i j hj ≫ a := by
  have sq : CommSq a Λ[n+1,i].ι p (yonedaEquiv.symm t) := by
    constructor
    apply horn.hom_ext
    intro j hj
    have e : horn.ι i j hj ≫ a ≫ p =
        horn.ι i j hj ≫ Λ[n+1,i].ι ≫ yonedaEquiv.symm t := by
      rw [h, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
    exact e
  let : HasLiftingProperty Λ[n+1,i].ι p := hp
  refine ⟨yonedaEquiv sq.lift, ?_, ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, sq.fac_right]
  · intro j hj
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      ← horn.ι_ι_assoc i j hj, sq.fac_left]

lemma target (hp : IsRightFibration p) {b : Y _⦋0⦌} (f : Edge b (p.app _ y)) :
    ∃ (x : X _⦋0⦌) (g : Edge x y), p.app _ x = b ∧ (g.map p).edge = f.edge := by
  obtain ⟨s, hs, h⟩ := fill p (hp 0 1 (by decide)) (SSet.const y) f.edge (by
    intro j hj
    fin_cases j
    · simp
    · exact (hj rfl).elim)
  have hy : X.δ 0 s = y := by
    apply SSet.yonedaEquiv.symm.injective
    rw [h 0 (by decide)]
    simp
  let g : Edge (X.δ 1 s) y := Edge.mk s rfl hy
  refine ⟨_, g, ?_, hs⟩
  rw [← (g.map p).src_eq, show (g.map p).edge = f.edge from hs, f.src_eq]

lemma source (hp : IsLeftFibration p) {b : Y _⦋0⦌} (f : Edge (p.app _ x) b) :
    ∃ (y : X _⦋0⦌) (g : Edge x y), p.app _ y = b ∧ (g.map p).edge = f.edge := by
  obtain ⟨s, hs, h⟩ := fill p (hp 0 0 (by decide)) (SSet.const x) f.edge (by
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · simp)
  have hx : X.δ 1 s = x := by
    apply SSet.yonedaEquiv.symm.injective
    rw [h 1 (by decide)]
    simp
  let g : Edge x (X.δ 0 s) := Edge.mk s hx rfl
  refine ⟨_, g, ?_, hs⟩
  rw [← (g.map p).tgt_eq, show (g.map p).edge = f.edge from hs, f.tgt_eq]

variable [Quasicategory X] [Quasicategory Y]
open EdgeProof

lemma rightTriangle (hp : IsRightFibration p) (f : Edge x y)
    (v : Edge (p.app _ y) (p.app _ x))
    (hv : edgeClass v ≫ edgeClass (f.map p) = 𝟙 _) :
    ∃ g : Edge y x, g.map p = v ∧ edgeClass g ≫ edgeClass f = 𝟙 _ := by
  let c := ((triangle v (f.map p) (.id _)).mpr hv).some
  obtain ⟨a, ha, hb⟩ := horn₂₂.isPushout.exists_desc
    (SSet.yonedaEquiv.symm (Edge.id y).edge) (SSet.yonedaEquiv.symm f.edge)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, Edge.tgt_eq, Edge.tgt_eq])
  obtain ⟨s, hs, h⟩ := fill p (hp 1 2 (by decide)) a c.simplex (by
    intro j hj
    have hj2 : j = 0 ∨ j = 1 := (by decide : ∀ k : Fin 3, k ≠ 2 → k = 0 ∨ k = 1) j hj
    rcases hj2 with rfl | rfl
    · rw [← Category.assoc, hb, SSet.yonedaEquiv_symm_comp, c.d₀]
      rfl
    · rw [← Category.assoc, ha, SSet.yonedaEquiv_symm_comp, c.d₁]
      exact congrArg SSet.yonedaEquiv.symm (congrArg Edge.edge (Edge.map_id y p)))
  have e₀ := SSet.yonedaEquiv.symm.injective ((h 0 (by decide)).trans hb)
  have e₁ := SSet.yonedaEquiv.symm.injective ((h 1 (by decide)).trans ha)
  have src : X.δ 1 (X.δ 2 s) = y := by
    have e : X.δ 1 (X.δ 2 s) = X.δ 1 (X.δ 1 s) :=
      ConcreteCategory.congr_hom (X.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl) s
    rw [e, e₁, Edge.src_eq]
  have tgt : X.δ 0 (X.δ 2 s) = x := by
    have e : X.δ 0 (X.δ 2 s) = X.δ 1 (X.δ 0 s) :=
      ConcreteCategory.congr_hom (X.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)) s
    rw [e, e₀, Edge.src_eq]
  let g := Edge.mk (X.δ 2 s) src tgt
  let d : Edge.CompStruct g f (.id y) := .mk s rfl e₀ e₁
  refine ⟨g, Edge.ext ?_, (triangle _ _ _).mp ⟨d⟩⟩
  rw [← (d.map p).d₂, Edge.CompStruct.map_simplex, show d.simplex = s from rfl, hs, c.d₂]

lemma leftTriangle (hp : IsLeftFibration p) (f : Edge x y)
    (v : Edge (p.app _ y) (p.app _ x))
    (hv : edgeClass (f.map p) ≫ edgeClass v = 𝟙 _) :
    ∃ g : Edge y x, g.map p = v ∧ edgeClass f ≫ edgeClass g = 𝟙 _ := by
  let c := ((triangle (f.map p) v (.id _)).mpr hv).some
  obtain ⟨a, ha, hb⟩ := horn₂₀.isPushout.exists_desc
    (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm (Edge.id x).edge)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
      Edge.src_eq, Edge.src_eq])
  obtain ⟨s, hs, h⟩ := fill p (hp 1 0 (by decide)) a c.simplex (by
    intro j hj
    have hj2 : j = 2 ∨ j = 1 := (by decide : ∀ k : Fin 3, k ≠ 0 → k = 2 ∨ k = 1) j hj
    rcases hj2 with rfl | rfl
    · rw [← Category.assoc, ha, SSet.yonedaEquiv_symm_comp, c.d₂]
      rfl
    · rw [← Category.assoc, hb, SSet.yonedaEquiv_symm_comp, c.d₁]
      exact congrArg SSet.yonedaEquiv.symm (congrArg Edge.edge (Edge.map_id x p)))
  have e₂ := SSet.yonedaEquiv.symm.injective ((h 2 (by decide)).trans ha)
  have e₁ := SSet.yonedaEquiv.symm.injective ((h 1 (by decide)).trans hb)
  have src : X.δ 1 (X.δ 0 s) = y := by
    have e : X.δ 0 (X.δ 2 s) = X.δ 1 (X.δ 0 s) :=
      ConcreteCategory.congr_hom (X.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)) s
    rw [← e, e₂, Edge.tgt_eq]
  have tgt : X.δ 0 (X.δ 0 s) = x := by
    have e : X.δ 0 (X.δ 1 s) = X.δ 0 (X.δ 0 s) :=
      ConcreteCategory.congr_hom (X.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl) s
    rw [← e, e₁, Edge.tgt_eq]
  let g := Edge.mk (X.δ 0 s) src tgt
  let d : Edge.CompStruct f g (.id x) := .mk s e₂ rfl e₁
  refine ⟨g, Edge.ext ?_, (triangle _ _ _).mp ⟨d⟩⟩
  rw [← (d.map p).d₀, Edge.CompStruct.map_simplex, show d.simplex = s from rfl, hs, c.d₀]

lemma rightReflect (hp : IsRightFibration p) (f : Edge x y)
    (hf : IsIso (edgeClass (f.map p))) : IsIso (edgeClass f) := by
  obtain ⟨v, hv⟩ := surj (inv (edgeClass (f.map p)))
  obtain ⟨g, hg, e⟩ := rightTriangle p hp f v (by rw [hv, IsIso.inv_hom_id])
  obtain ⟨d, _, k⟩ := rightTriangle p hp g (f.map p) (by rw [hg, hv, IsIso.hom_inv_id])
  have eq : edgeClass d = edgeClass f := by
    calc
      _ = edgeClass d ≫ (edgeClass g ≫ edgeClass f) := by rw [e, Category.comp_id]
      _ = _ := by rw [← Category.assoc, k, Category.id_comp]
  rw [eq] at k
  exact ⟨_, k, e⟩

lemma leftReflect (hp : IsLeftFibration p) (f : Edge x y)
    (hf : IsIso (edgeClass (f.map p))) : IsIso (edgeClass f) := by
  obtain ⟨v, hv⟩ := surj (inv (edgeClass (f.map p)))
  obtain ⟨g, hg, e⟩ := leftTriangle p hp f v (by rw [hv, IsIso.hom_inv_id])
  obtain ⟨d, _, k⟩ := leftTriangle p hp g (f.map p) (by rw [hg, hv, IsIso.inv_hom_id])
  have eq : edgeClass d = edgeClass f := by
    calc
      _ = (edgeClass f ≫ edgeClass g) ≫ edgeClass d := by rw [e, Category.id_comp]
      _ = _ := by rw [Category.assoc, k, Category.comp_id]
  rw [eq] at k
  exact ⟨_, e, k⟩

lemma reflectFunctor
    (h : ∀ {a b : X _⦋0⦌} (f : Edge a b), IsIso (edgeClass (f.map p)) → IsIso (edgeClass f))
    (T : EdgeTheory.{u}) : (T.map p).ReflectsIsomorphisms := by
  constructor
  rintro ⟨x⟩ ⟨y⟩ f hf
  obtain ⟨g, rfl⟩ := surj (x := x) (y := y) f
  apply h
  rw [← T.push_class]
  exact hf

end IsoProof
open IsoProof EdgeProof

theorem rightIso : RightIso.{u} := by
  intro X Y i j p hp
  refine ⟨reflectFunctor p (rightReflect p hp), ?_, ?_⟩
  · intro x b f hf
    obtain ⟨v, hv⟩ := surj (inv (edgeClass f))
    obtain ⟨y, g, rfl, hg⟩ := target p hp v
    have eg : g.map p = v := Edge.ext hg
    obtain ⟨d, hd, _⟩ := rightTriangle p hp g f (by rw [eg, hv, IsIso.hom_inv_id])
    refine ⟨y, d, rfl, congrArg Edge.edge hd, rightReflect p hp d ?_⟩
    rwa [hd]
  · intro y a f hf
    obtain ⟨x, g, rfl, hg⟩ := target p hp f
    refine ⟨x, g, rfl, hg, rightReflect p hp g ?_⟩
    rwa [show g.map p = f from Edge.ext hg]

theorem leftIso : LeftIso.{u} := by
  intro X Y i j p hp
  refine ⟨reflectFunctor p (leftReflect p hp), ?_, ?_⟩
  · intro x b f hf
    obtain ⟨y, g, rfl, hg⟩ := source p hp f
    refine ⟨y, g, rfl, hg, leftReflect p hp g ?_⟩
    rwa [show g.map p = f from Edge.ext hg]
  · intro y a f hf
    obtain ⟨v, hv⟩ := surj (inv (edgeClass f))
    obtain ⟨x, g, rfl, hg⟩ := source p hp v
    have eg : g.map p = v := Edge.ext hg
    obtain ⟨d, hd, _⟩ := leftTriangle p hp g f (by rw [eg, hv, IsIso.inv_hom_id])
    refine ⟨x, d, rfl, congrArg Edge.edge hd, leftReflect p hp d ?_⟩
    rwa [hd]

end JointFoundations.FND08
