import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.FatProjection
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-! Comparison of the face-only realization with ordinary realization.

The comparison uses the skeleta of the original simplicial set. To compare
their attachments, factor the maps of each attaching span through their
simplicial mapping cylinders and apply deformation retraction to the
resulting inclusions.
-/

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory Opposite Convexity
open scoped Simplicial Topology unitInterval

universe u v

noncomputable section

namespace KTheoryFoundations.Topology

open TopologyModelSpec

/-- Evaluation of a simplicial map into a singular set by the actual adjunction counit. -/
abbrev singularEvaluation := @singularEvaluationModel

/-- On a singular simplex chart, the actual counit is the continuous map
represented by its label. -/
theorem singularCounit_simplexMap (Y : TopCat.{u}) {n : SimplexCategory}
    (a : (TopCat.toSSet.obj Y).obj (op n)) :
    simplexMap a ≫ sSetTopAdj.counit.app Y = a.down := by
  have h := congrArg (fun f : TopCat.toSSet.obj Y ⟶ TopCat.toSSet.obj Y =>
    (f.app (op n) a).down) (sSetTopAdj.right_triangle_components Y)
  change ((sSetTopAdj.unit.app (TopCat.toSSet.obj Y)).app (op n) a).down ≫
    sSetTopAdj.counit.app Y = a.down at h
  rw [sSetTopAdj_unit_app_app_down] at h
  exact h

namespace FatRealization

/-- Adjoin degeneracies freely to the face operators of the original set. -/
abbrev completion := @completionModel
/-- Evaluate the formal degeneracy by pulling the original label back along it. -/
abbrev projection := @projectionModel
abbrev ofSimplex := @ofSimplexModel
abbrev projectionNatTrans := @projectionNatTransModel
/-- Compatible simplex charts viewed as singular simplices. -/
abbrev singularChartMap := @singularChartMapModel

open private simplex_ext restrict_factorization
  from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.FatProjection

private theorem restrict_epi {X : SSet.{u}} {m n : SimplexCategory}
    (f : m ⟶ n) [Epi f] (x : Simplex X n) :
    restrict f x = ⟨x.target, f ≫ x.projection, by let := x.epi_projection; infer_instance, x.label⟩ := by
  let : Epi x.projection := x.epi_projection
  have h := restrict_factorization f x (f ≫ x.projection) (𝟙 _) (by simp)
  have hi : X.map (𝟙 x.target).op x.label = x.label := by simp
  rw [hi] at h
  exact h

theorem ofSimplex_nondegenerate {X : SSet.{u}} {n : ℕ} (a : X _⦋n⦌) :
    (ofSimplex a : (completion X) _⦋n⦌) ∈ (completion X).nonDegenerate n := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.mem_degenerate_iff]
  rintro ⟨m, hmn, f, hf, x, hx⟩
  let : Epi f := hf
  change restrict f x = ofSimplex a at hx
  rw [restrict_epi f x] at hx
  have he : x.target = ⦋n⦌ := congrArg Simplex.target hx
  have hle := @SimplexCategory.len_le_of_epi _ _ x.projection x.epi_projection
  rw [he] at hle
  exact (not_le_of_gt hmn) hle

/-- Every nondegenerate simplex of the completion comes from an original
simplex, including labels that were originally degenerate. -/
theorem exists_ofSimplex_of_nondegenerate {X : SSet.{u}} {n : ℕ}
    (a : (completion X).nonDegenerate n) :
    ∃ b : X _⦋n⦌, ofSimplex b = a.val := by
  obtain ⟨⟨j, e, he, b⟩, ha⟩ := a
  let : Epi e := he
  have hj : j.len = n := by
    apply le_antisymm (SimplexCategory.len_le_of_epi e)
    by_contra! hlt
    apply ha
    cases j using SimplexCategory.rec
    refine ⟨_, hlt, e, ofSimplex b, ?_⟩
    change restrict e (ofSimplex b) = _
    simpa [ofSimplex, ofSimplexModel] using restrict_epi e (ofSimplex b)
  have ht : j = ⦋n⦌ := SimplexCategory.ext hj
  subst j
  have hi : IsIso e := (SimplexCategory.isIso_iff_of_epi e).mpr rfl
  obtain rfl := SimplexCategory.eq_id_of_isIso e
  exact ⟨b, rfl⟩

@[simp]
theorem projection_ofSimplex {X : SSet.{u}} {n : SimplexCategory}
    (a : X.obj (op n)) : (projection X).app _ (ofSimplex a) = a := by
  change X.map (𝟙 n).op a = a
  simp

theorem ofSimplex_injective (X : SSet.{u}) (n : SimplexCategory) :
    Function.Injective (ofSimplex (X := X) (n := n)) := by
  intro a b h
  have h' := congrArg ((projection X).app (op n)) h
  change X.map (𝟙 n).op a = X.map (𝟙 n).op b at h'
  simpa using h'


/-- In the completion all faces of nondegenerate simplices are nondegenerate. -/
theorem restrict_nondegenerate {X : SSet.{u}} {m n : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (a : (completion X).nonDegenerate n) :
    (completion X).map f.op a.val ∈ (completion X).nonDegenerate m := by
  obtain ⟨b, hb⟩ := exists_ofSimplex_of_nondegenerate a
  rw [← hb, restrict_ofSimplex]
  exact ofSimplex_nondegenerate _

instance {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] : Mono (functor.map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [CategoryTheory.mono_iff_injective]
  intro a b h
  have hi := (CategoryTheory.mono_iff_injective (f.app (op a.target))).mp inferInstance
  obtain ⟨j, e, he, x⟩ := a
  obtain ⟨k, d, hd, y⟩ := b
  change (⟨j, e, he, f.app _ x⟩ : Simplex Y _) = ⟨k, d, hd, f.app _ y⟩ at h
  have hj := congrArg Simplex.target h
  dsimp at hj
  subst k
  have hp := congrArg (fun c : Simplex Y n.unop =>
    (⟨c.target, c.projection⟩ : Σ k, n.unop ⟶ k)) h
  have hb := congrArg (fun c : Simplex Y n.unop =>
    (⟨c.target, c.label⟩ : Σ k, Y.obj (op k))) h
  have heq : e = d := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
  have hxy : f.app (op j) x = f.app (op j) y := eq_of_heq (Sigma.mk.inj_iff.mp hb).2
  exact simplex_ext rfl (by simpa using heq) (by simpa using hi hxy)

open private Barycentric realizationChart realizationChart_map realizationChart_naturality
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

theorem singularChartMap_evaluation {S : SSet.{u}} {Z : TopCat.{u}}
    (D : ∀ {n : SimplexCategory}, S.obj (op n) → C(Barycentric n, Z)) (hD)
    {n : SimplexCategory} (x : S.obj (op n)) (t : Barycentric n) :
    singularEvaluation (singularChartMap D hD) (realizationChart x t) = D x t := by
  let g := singularChartMap D hD
  change sSetTopAdj.counit.app Z (realization.map g (realizationChart x t)) = _
  rw [realizationChart_naturality]
  have he := congrArg (fun f : SimplexCategory.toTop.obj n ⟶ Z => f (ULift.up t))
    (singularCounit_simplexMap Z (g.app _ x))
  exact he

private abbrev nextShape (n : SimplexCategory) : SimplexCategory := ⦋n.len + 1⦌

private def firstVertices (n : SimplexCategory) : n ⟶ nextShape n :=
  SimplexCategory.Hom.mk Fin.castSuccOrderEmb.toOrderHom

private def finalVertex (n : SimplexCategory) : ⦋0⦌ ⟶ nextShape n :=
  SimplexCategory.const _ _ (Fin.last (n.len + 1))

private def appendTerminal {m n : SimplexCategory} (f : m ⟶ n) : nextShape m ⟶ n :=
  SimplexCategory.Hom.mk
    { toFun := Fin.snoc f.toOrderHom (Fin.last n.len)
      monotone' := by
        intro i j hij
        induction i using Fin.lastCases <;> induction j using Fin.lastCases
        · rfl
        · exact (False.elim ((Fin.not_le.mpr (Fin.castSucc_lt_last _)) hij))
        · simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact Fin.le_last _
        · simp only [Fin.snoc_castSucc]
          exact f.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.mp hij) }

private def extendOperator {m n : SimplexCategory} (f : m ⟶ n) :
    nextShape m ⟶ nextShape n := appendTerminal (f ≫ firstVertices n)

private theorem appendTerminal_last {m n : SimplexCategory} (f : m ⟶ n) :
    (appendTerminal f).toOrderHom (Fin.last (m.len + 1)) = Fin.last n.len :=
  @Fin.snoc_last (m.len + 1) (fun _ => Fin (n.len + 1)) _ f.toOrderHom

private theorem appendTerminal_castSucc {m n : SimplexCategory} (f : m ⟶ n)
    (j : Fin (m.len + 1)) :
    (appendTerminal f).toOrderHom j.castSucc = f.toOrderHom j :=
  @Fin.snoc_castSucc (m.len + 1) (fun _ => Fin (n.len + 1)) _ f.toOrderHom j

private theorem extendOperator_last {m n : SimplexCategory} (f : m ⟶ n) :
    (extendOperator f).toOrderHom (Fin.last (m.len + 1)) = Fin.last (n.len + 1) :=
  appendTerminal_last _

private theorem extendOperator_castSucc {m n : SimplexCategory} (f : m ⟶ n)
    (j : Fin (m.len + 1)) :
    (extendOperator f).toOrderHom j.castSucc = (f.toOrderHom j).castSucc :=
  appendTerminal_castSucc _ j

private theorem firstVertices_extendOperator {m n : SimplexCategory} (f : m ⟶ n) :
    firstVertices m ≫ extendOperator f = f ≫ firstVertices n := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  exact extendOperator_castSucc f j

private theorem extendOperator_comp {k m n : SimplexCategory} (f : k ⟶ m) (g : m ⟶ n) :
    extendOperator (f ≫ g) = extendOperator f ≫ extendOperator g := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change (extendOperator (f ≫ g)).toOrderHom j =
    (extendOperator g).toOrderHom ((extendOperator f).toOrderHom j)
  induction j using Fin.lastCases <;>
    simp only [extendOperator_last, extendOperator_castSucc]
  rfl

private theorem extendOperator_epi {m n : SimplexCategory} (f : m ⟶ n) [Epi f] :
    Epi (extendOperator f) := by
  rw [SimplexCategory.epi_iff_surjective]
  intro j
  induction j using Fin.lastCases with
  | last => exact ⟨Fin.last _, extendOperator_last f⟩
  | cast j =>
    obtain ⟨i, hi⟩ := (SimplexCategory.epi_iff_surjective (f := f)).mp inferInstance j
    exact ⟨i.castSucc, (extendOperator_castSucc f i).trans (congrArg Fin.castSucc hi)⟩

private theorem extendOperator_mono {m n : SimplexCategory} (f : m ⟶ n) [Mono f] :
    Mono (extendOperator f) := by
  rw [SimplexCategory.mono_iff_injective]
  have h := (SimplexCategory.mono_iff_injective (f := f)).mp inferInstance
  intro i j hij
  change (extendOperator f).toOrderHom i = (extendOperator f).toOrderHom j at hij
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · rfl
  · simp only [extendOperator_last, extendOperator_castSucc] at hij
    exact (Fin.castSucc_ne_last _ hij.symm).elim
  · simp only [extendOperator_last, extendOperator_castSucc] at hij
    exact (Fin.castSucc_ne_last _ hij).elim
  · simp only [extendOperator_castSucc, Fin.castSucc_inj] at hij
    exact congrArg Fin.castSucc (h hij)

private theorem extendOperator_appendTerminal {k m n : SimplexCategory}
    (f : k ⟶ m) (g : m ⟶ n) :
    extendOperator f ≫ appendTerminal g = appendTerminal (f ≫ g) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change (appendTerminal g).toOrderHom ((extendOperator f).toOrderHom j) =
    (appendTerminal (f ≫ g)).toOrderHom j
  induction j using Fin.lastCases <;>
    simp only [extendOperator_last, extendOperator_castSucc, appendTerminal_last,
      appendTerminal_castSucc]
  rfl

/-- Extend a simplex of the fat standard simplex by a new final vertex.
Its label is the old sequence followed by the last vertex of the target. -/
def appendSimplex {m n : SimplexCategory} (x : Simplex (SSet.stdSimplex.{u}.obj n) m) :
    Simplex (SSet.stdSimplex.{u}.obj n) (nextShape m) :=
  ⟨nextShape x.target, extendOperator x.projection,
    by let := x.epi_projection; exact extendOperator_epi x.projection,
    SSet.stdSimplex.objEquiv.symm (appendTerminal (SSet.stdSimplex.objEquiv x.label))⟩

theorem appendSimplex_restrict {k m n : SimplexCategory}
    (f : k ⟶ m) (x : Simplex (SSet.stdSimplex.{u}.obj n) m) :
    restrict (extendOperator f) (appendSimplex x) = appendSimplex (restrict f x) := by
  let g := f ≫ x.projection
  let e := factorThruImage g
  let i := image.ι g
  have : Epi e := inferInstanceAs (Epi (factorThruImage g))
  have : Mono i := inferInstanceAs (Mono (image.ι g))
  let : Epi (extendOperator e) := extendOperator_epi e
  let : Mono (extendOperator i) := extendOperator_mono i
  have h : extendOperator e ≫ extendOperator i =
      extendOperator f ≫ (appendSimplex x).projection := by
    rw [← extendOperator_comp, image.fac]
    exact extendOperator_comp f x.projection
  have hr := @restrict_factorization _ _ _ _ (extendOperator f) (appendSimplex x)
    (extendOperator e) (extendOperator_epi e) (extendOperator i) (extendOperator_mono i) h
  rw [hr]
  have he : nextShape (image g) = (appendSimplex (restrict f x)).target := rfl
  apply simplex_ext he
  · simp [restrict, appendSimplex, g, e]
  · change (SSet.stdSimplex.obj _).map (extendOperator i).op
      (SSet.stdSimplex.objEquiv.symm (appendTerminal (SSet.stdSimplex.objEquiv x.label))) =
      SSet.stdSimplex.objEquiv.symm (appendTerminal (i ≫ SSet.stdSimplex.objEquiv x.label))
    rw [SSet.stdSimplex.map_objEquiv_symm]
    exact congrArg SSet.stdSimplex.objEquiv.symm (extendOperator_appendTerminal i _)

private theorem firstVertices_appendTerminal {m n : SimplexCategory} (f : m ⟶ n) :
    firstVertices m ≫ appendTerminal f = f := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  exact appendTerminal_castSucc f j

private theorem appendSimplex_firstVertices {m n : SimplexCategory}
    (x : Simplex (SSet.stdSimplex.{u}.obj n) m) :
    restrict (firstVertices m) (appendSimplex x) = x := by
  let : Epi x.projection := x.epi_projection
  have hi : Mono (firstVertices x.target) :=
    SimplexCategory.mono_iff_injective.mpr (Fin.castSucc_injective (x.target.len + 1))
  have h := @restrict_factorization _ _ _ _ (firstVertices m) (appendSimplex x)
    x.projection x.epi_projection (firstVertices x.target) hi
    (firstVertices_extendOperator x.projection).symm
  rw [h]
  refine @simplex_ext _ _ _ x rfl ?_ ?_
  · simp
  · change (SSet.stdSimplex.obj n).map (firstVertices x.target).op
      (SSet.stdSimplex.objEquiv.symm (appendTerminal (SSet.stdSimplex.objEquiv x.label))) = x.label
    rw [SSet.stdSimplex.map_objEquiv_symm]
    exact (congrArg SSet.stdSimplex.objEquiv.symm
      (firstVertices_appendTerminal (SSet.stdSimplex.objEquiv x.label))).trans
      (Equiv.symm_apply_apply _ _)

private def terminalSimplex (n : SimplexCategory) :
    (completion (SSet.stdSimplex.{u}.obj n)) _⦋0⦌ :=
  ofSimplex (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n (Fin.last n.len)))

private theorem appendSimplex_finalVertex {m n : SimplexCategory}
    (x : Simplex (SSet.stdSimplex.{u}.obj n) m) :
    restrict (finalVertex m) (appendSimplex x) = terminalSimplex n := by
  have hi : Mono (finalVertex x.target) :=
    SimplexCategory.mono_iff_injective.mpr (fun (i j : Fin 1) _ => Subsingleton.elim i j)
  have he : finalVertex x.target = finalVertex m ≫ (appendSimplex x).projection := by
    apply SimplexCategory.Hom.ext_zero_left
    change Fin.last (x.target.len + 1) =
      (extendOperator x.projection).toOrderHom (Fin.last (m.len + 1))
    exact (extendOperator_last x.projection).symm
  have h := @restrict_factorization _ _ _ _ (finalVertex m) (appendSimplex x)
    (𝟙 ⦋0⦌) inferInstance (finalVertex x.target) hi ((Category.id_comp _).trans he)
  rw [h]
  have ht : ⦋0⦌ = (terminalSimplex.{u} n).target := rfl
  refine @simplex_ext _ _ _ (terminalSimplex.{u} n) ht ?_ ?_
  · simp [terminalSimplex, ofSimplex, ofSimplexModel]
  · change (SSet.stdSimplex.obj n).map (finalVertex x.target).op
      (SSet.stdSimplex.objEquiv.symm (appendTerminal (SSet.stdSimplex.objEquiv x.label))) = _
    rw [SSet.stdSimplex.map_objEquiv_symm]
    apply congrArg SSet.stdSimplex.objEquiv.symm
    apply SimplexCategory.Hom.ext_zero_left
    exact appendTerminal_last (SSet.stdSimplex.objEquiv x.label)

private def conePoint {m : SimplexCategory} (p : Barycentric m × I) :
    Barycentric (nextShape m) :=
  convexCombPair (R := ℝ) (unitInterval.symm p.2) p.2
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
    (p.1.map (firstVertices m)) (StdSimplex.single (Fin.last (m.len + 1)))

private theorem conePoint_natural {m n : SimplexCategory} (f : m ⟶ n)
    (t : Barycentric m) (s : I) :
    (conePoint (t, s)).map (extendOperator f) = conePoint (t.map f, s) := by
  have he := (StdSimplex.isAffineMap_map ℝ (extendOperator f)).map_convexCombPair
    (s := (unitInterval.symm s : ℝ)) (t := (s : ℝ)) (unitInterval.nonneg _) (unitInterval.nonneg _)
    (by simp) (t.map (firstVertices m)) (StdSimplex.single (Fin.last (m.len + 1)))
  unfold conePoint
  rw [he]
  have h₁ : (t.map (firstVertices m)).map (extendOperator f) =
      (t.map f).map (firstVertices n) := by
    rw [← StdSimplex.map_comp, ← StdSimplex.map_comp]
    exact congrArg (fun a : m ⟶ nextShape n => t.map a) (firstVertices_extendOperator f)
  rw [h₁, StdSimplex.map_single]
  congr 1
  exact congrArg StdSimplex.single (extendOperator_last f)

private theorem continuous_conePoint (m : SimplexCategory) :
    Continuous (conePoint (m := m)) := by
  let c : Barycentric (nextShape m) := StdSimplex.single (Fin.last (m.len + 1))
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  apply continuous_pi
  intro j
  have h (p : Barycentric m × I) :
      (conePoint p).weights j =
        (1 - (p.2 : ℝ)) * (p.1.map (firstVertices m)).weights j + (p.2 : ℝ) * c.weights j := by
    have he := StdSimplex.weights_convexCombPair (p.1.map (firstVertices m)) c
      (unitInterval.symm p.2 : ℝ) (p.2 : ℝ) (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
    simpa only [conePoint, c, unitInterval.coe_symm_eq, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul] using
      congrArg (fun w : Fin ((nextShape m).len + 1) →₀ ℝ => w j) he
  simp only [Function.comp_def, h]
  have h₁ : Continuous (fun p : Barycentric m × I => (p.1.map (firstVertices m)).weights j) :=
    (StdSimplex.continuous_weights_apply ℝ j).comp
      ((StdSimplex.continuous_map ℝ (firstVertices m)).comp continuous_fst)
  have h₂ : Continuous (fun p : Barycentric m × I => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub h₂).mul h₁).add (h₂.mul continuous_const)

abbrev FatStandardSimplex (n : SimplexCategory) : SSet.{u} :=
  completion (SSet.stdSimplex.{u}.obj n)

private def coneChart {m n : SimplexCategory} (x : (FatStandardSimplex.{u} n).obj (op m)) :
    C(Barycentric m, C(I, realization.obj (FatStandardSimplex.{u} n))) :=
  ContinuousMap.curry ((realizationChart (X := FatStandardSimplex.{u} n)
    (appendSimplex x)).comp ⟨conePoint (m := m), continuous_conePoint m⟩)

private theorem coneChart_natural {k m n : SimplexCategory} (f : k ⟶ m)
    (x : (FatStandardSimplex.{u} n).obj (op m)) (t : Barycentric k) :
    coneChart ((FatStandardSimplex.{u} n).map f.op x) t = coneChart x (t.map f) := by
  ext s
  change realizationChart (X := FatStandardSimplex n) (appendSimplex (restrict f x))
      (conePoint (t, s)) =
    realizationChart (X := FatStandardSimplex n) (appendSimplex x) (conePoint (t.map f, s))
  rw [← appendSimplex_restrict, ← show (FatStandardSimplex n).map (extendOperator f).op
      (appendSimplex x) = restrict (extendOperator f) (appendSimplex x) from rfl,
    realizationChart_map, conePoint_natural]

private def fatSimplexCone (n : SimplexCategory) :
    C(realization.obj (FatStandardSimplex.{u} n), C(I, realization.obj (FatStandardSimplex.{u} n))) :=
  (singularEvaluation (Y := TopCat.of C(I, realization.obj (FatStandardSimplex.{u} n)))
    (singularChartMap (fun {m} x => coneChart (m := m) (n := n) x)
      (fun {k m} f x t => coneChart_natural (k := k) (m := m) (n := n) f x t))).hom

private theorem fatSimplexCone_chart {m n : SimplexCategory}
    (x : (FatStandardSimplex.{u} n).obj (op m)) (t : Barycentric m) :
    fatSimplexCone n (realizationChart (X := FatStandardSimplex n) x t) = coneChart x t :=
  singularChartMap_evaluation (Z := TopCat.of C(I, realization.obj (FatStandardSimplex.{u} n)))
    (fun {m} x => coneChart (m := m) (n := n) x)
    (fun {k m} f x t => coneChart_natural (k := k) (m := m) (n := n) f x t) x t

open private realizationChart_zero from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

/-- Appending the terminal vertex contracts the fat realization of a
representable simplex. -/
theorem contractibleSpace_fatStandardSimplex (n : SimplexCategory) :
    ContractibleSpace (realization.obj (FatStandardSimplex.{u} n)) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨vertex (terminalSimplex.{u} n), ⟨{
    toContinuousMap := ⟨fun p => fatSimplexCone n p.2 p.1,
      (ContinuousMap.continuous_uncurry_of_continuous (fatSimplexCone n)).comp continuous_swap⟩
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro p
    obtain ⟨m, x, ⟨t⟩, rfl⟩ := exists_simplexMap_eq (FatStandardSimplex.{u} n) p
    change fatSimplexCone n (realizationChart x t) 0 = realizationChart x t
    rw [fatSimplexCone_chart]
    change realizationChart (X := FatStandardSimplex n) (appendSimplex x) (conePoint (t, 0)) = _
    rw [show conePoint (t, 0) = t.map (firstVertices m) by simp [conePoint],
      ← realizationChart_map]
    exact congrArg (fun a : (FatStandardSimplex n).obj (op m) => realizationChart a t)
      (appendSimplex_firstVertices x)
  · intro p
    obtain ⟨m, x, ⟨t⟩, rfl⟩ := exists_simplexMap_eq (FatStandardSimplex.{u} n) p
    change fatSimplexCone n (realizationChart x t) 1 = vertex (terminalSimplex n)
    rw [fatSimplexCone_chart]
    let w : Barycentric ⦋0⦌ := StdSimplex.single 0
    have hw : conePoint (t, 1) = w.map (finalVertex m) := by
      simp [conePoint, w, finalVertex]
      rfl
    change realizationChart (X := FatStandardSimplex n) (appendSimplex x) (conePoint (t, 1)) = _
    rw [hw, ← realizationChart_map]
    have he := congrArg (fun a : (FatStandardSimplex n) _⦋0⦌ => realizationChart a w)
      (appendSimplex_finalVertex x)
    exact he.trans (realizationChart_zero _ w)

section Colimits

universe r s

variable {J : Type r} [Category.{s} J] {D : J ⥤ SSet.{u}} (c : Cocone D)
variable (n : SimplexCategoryᵒᵖ)

private abbrev atShape (k : SimplexCategoryᵒᵖ) : SSet.{u} ⥤ Type u :=
  (evaluation _ _).obj k

/-- A cocone out of the completed diagram restricts to a cocone for each
surjection added at the chosen degree. -/
private def coconeAtProjection
    (A : Cocone (D ⋙ functor.{u} ⋙ atShape n)) {k : SimplexCategory} (e : n.unop ⟶ k) [Epi e] :
    Cocone (D ⋙ atShape (op k)) where
  pt := A.pt
  ι :=
    { app := fun j => ↾fun x => A.ι.app j (⟨k, e, inferInstance, x⟩ : Simplex (D.obj j) n.unop)
      naturality := fun i j f => by
        apply ConcreteCategory.hom_ext
        intro x
        change A.ι.app j (⟨k, e, inferInstance, (D.map f).app _ x⟩ :
            Simplex (D.obj j) n.unop) =
          A.ι.app i (⟨k, e, inferInstance, x⟩ : Simplex (D.obj i) n.unop)
        exact ConcreteCategory.congr_hom (A.w f) ⟨k, e, inferInstance, x⟩ }

/-- The free degeneracy completion preserves colimits. At any simplicial
degree, the colimit can be computed separately for each projection. -/
def isColimit_completion [HasColimitsOfShape J (Type u)] (hc : IsColimit c) : IsColimit (functor.mapCocone c) := by
  apply evaluationJointlyReflectsColimits
  intro n
  let c₀ (k : SimplexCategory) := (atShape (op k)).mapCocone c
  let h₀ (k : SimplexCategory) := isColimitOfPreserves (atShape (op k)) hc
  let f (A : Cocone (D ⋙ functor.{u} ⋙ atShape n))
      (x : Simplex c.pt n.unop) : A.pt :=
    let : Epi x.projection := x.epi_projection
    (h₀ x.target).desc (coconeAtProjection n A x.projection) x.label
  refine
    { desc := fun A => ↾(f A)
      fac := ?_
      uniq := ?_ }
  · intro A j
    apply ConcreteCategory.hom_ext
    rintro ⟨k, e, he, x⟩
    let : Epi e := he
    exact ConcreteCategory.congr_hom ((h₀ k).fac (coconeAtProjection n A e) j) x
  · intro A u hu
    apply ConcreteCategory.hom_ext
    rintro ⟨k, e, he, x⟩
    let : Epi e := he
    obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit (h₀ k) x
    change (c.ι.app j).app (op k) y = x at hy
    subst x
    exact (ConcreteCategory.congr_hom (hu j) (⟨k, e, he, y⟩ : Simplex (D.obj j) n.unop)).trans
      (ConcreteCategory.congr_hom ((h₀ k).fac (coconeAtProjection n A e) j) y).symm

instance [HasColimitsOfShape J (Type u)] : PreservesColimitsOfShape J functor.{u} where
  preservesColimit := ⟨fun hc => ⟨isColimit_completion _ hc⟩⟩

end Colimits


section Comparison

open P202.Topology P202Specs.Topology

private abbrev HomotopyEquivalence {X Y : TopCat.{u}} (f : X ⟶ Y) : Prop :=
  HasHomotopyInverse f.hom

private abbrev RealizedEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  HomotopyEquivalence (realization.map f)

private theorem homotopyEquivalence_iso {X Y : TopCat.{u}} (e : X ≅ Y) :
    HomotopyEquivalence e.hom := homeomorph_hasHomotopyInverse (TopCat.homeoOfIso e)

private theorem homotopyEquivalence_comp {X Y Z : TopCat.{u}}
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : HomotopyEquivalence f) (hg : HomotopyEquivalence g) :
    HomotopyEquivalence (f ≫ g) := homotopyInverse_comp _ _ hf hg

private theorem homotopyEquivalence_of_comp_left {X Y Z : TopCat.{u}}
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : HomotopyEquivalence f) (hfg : HomotopyEquivalence (f ≫ g)) :
    HomotopyEquivalence g := by
  obtain ⟨r, hr, hs⟩ := hf
  have h : ((g.hom.comp f.hom).comp r).Homotopic g.hom := by
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.comp_id] using
      (ContinuousMap.Homotopic.refl g.hom).comp hs
  exact homotopyInverse_of_homotopic h.symm
    (homotopyInverse_comp _ _ ⟨f.hom, hs, hr⟩ hfg)

private theorem homotopyEquivalence_of_comp_right {X Y Z : TopCat.{u}}
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : HomotopyEquivalence g) (hfg : HomotopyEquivalence (f ≫ g)) :
    HomotopyEquivalence f := by
  obtain ⟨r, hr, hs⟩ := hg
  have h : (r.comp (g.hom.comp f.hom)).Homotopic f.hom := by
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
      hr.comp (ContinuousMap.Homotopic.refl f.hom)
  exact homotopyInverse_of_homotopic h.symm
    (homotopyInverse_comp _ _ hfg ⟨g.hom, hs, hr⟩)

private theorem weakEquivalence_of_homotopyInverse {X Y : TopCat.{u}} {f : X ⟶ Y}
    (hf : HomotopyEquivalence f) : IsWeakHomotopyEquivalence f.hom := by
  obtain ⟨g, hg, hf⟩ := hf
  have hi (Z : TopCat.{u}) : IsWeakHomotopyEquivalence (ContinuousMap.id Z) :=
    homeomorph_weakHomotopyEquivalence (Homeomorph.refl Z)
  have hgf := weakHomotopyEquivalence_of_homotopic hg.symm (hi X)
  have hfg := weakHomotopyEquivalence_of_homotopic hf.symm (hi Y)
  constructor
  · have h₁ : Function.Bijective (componentMap g ∘ componentMap f.hom) := by
      simpa only [componentMap_comp] using hgf.1
    have h₂ : Function.Bijective (componentMap f.hom ∘ componentMap g) := by
      simpa only [componentMap_comp] using hfg.1
    exact ⟨h₁.1.of_comp, h₂.2.of_comp⟩
  · intro n x
    let f₀ : PointedMap X Y x (f x) := ⟨f.hom, rfl⟩
    let g₀ : PointedMap Y X (f x) (g (f x)) := ⟨g, rfl⟩
    let f₁ : PointedMap X Y (g (f x)) (f (g (f x))) := ⟨f.hom, rfl⟩
    have h₁ : Function.Bijective (higherInduced n g₀ ∘ higherInduced n f₀) := by
      have h := hgf.2 n x
      change Function.Bijective (higherInduced n (g₀.comp f₀)) at h
      simpa only [higherInduced_comp, MonoidHom.coe_comp] using h
    have h₂ : Function.Bijective (higherInduced n f₁ ∘ higherInduced n g₀) := by
      have h := hfg.2 n (f x)
      change Function.Bijective (higherInduced n (f₁.comp g₀)) at h
      simpa only [higherInduced_comp, MonoidHom.coe_comp] using h
    exact h₁.of_comp_left h₂.1.of_comp

/-- The realized inclusion has a retraction whose homotopy fixes its domain. -/
private theorem realizedStrongDeformation {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i]
    (hi : RealizedEquivalence i) :
    ∃ (r : realization.obj Y ⟶ realization.obj X)
      (H : C(realization.obj Y × I, realization.obj Y)),
      realization.map i ≫ r = 𝟙 _ ∧
      (∀ y, H (y, 0) = y) ∧
      (∀ y, H (y, 1) = realization.map i (r y)) ∧
      (∀ x t, H (realization.map i x, t) = realization.map i x) := by
  let A := SSet.Subcomplex.range i
  let : P202.Cellular.CWStructure (realization.obj Y) := realizationCWStructure Y
  let B := realizationCWSubcomplex A
  let e : realization.obj X ≃ₜ B.carrier :=
    (TopCat.homeoOfIso (realization.mapIso (asIso (SSet.Subcomplex.toRange i)))).trans
      (((realizationSubcomplexClosedEmbedding A).isEmbedding.toHomeomorph).trans
        (Homeomorph.setCongr (realizationCWSubcomplex_carrier A).symm))
  have he (x : realization.obj X) : (e x).val = realization.map i x := by
    change realization.map A.ι (realization.map (SSet.Subcomplex.toRange i) x) = _
    rw [← TopCat.comp_app, ← Functor.map_comp]
    rfl
  have hcomp : (realization.map i).hom.comp (e.symm : C(B.carrier, realization.obj X)) =
      P202Specs.Topology.subspaceInclusion B.carrier := by
    ext b
    exact (he (e.symm b)).symm.trans (congrArg Subtype.val (e.apply_symm_apply b))
  have hw : P202Specs.Topology.IsWeakHomotopyEquivalenceInclusion B.carrier := by
    change IsWeakHomotopyEquivalence (P202Specs.Topology.subspaceInclusion B.carrier)
    rw [← hcomp]
    exact weakHomotopyEquivalence_comp _ _ (homeomorph_weakHomotopyEquivalence e.symm)
      (weakEquivalence_of_homotopyInverse hi)
  obtain ⟨r, H, hr, hzero, hone, hfix⟩ := whiteheadSubcomplexRetraction B hw
  refine ⟨TopCat.ofHom ((e.symm : C(B.carrier, realization.obj X)).comp r), H, ?_, hzero,
    ?_, ?_⟩
  · ext x
    change e.symm (r (realization.map i x)) = x
    rw [← he, hr, e.symm_apply_apply]
  · intro y
    exact (hone y).trans ((he _).symm.trans (by
      change (e (e.symm (r y))).val = (r y).val
      rw [e.apply_symm_apply])).symm
  · intro x t
    rw [← he]
    exact hfix (e x) t

/-- Pushing out a strong deformation retract preserves its homotopy inverse. -/
private theorem pushoutEquivalence_of_deformation {A B D P : TopCat.{u}}
    {i : A ⟶ B} {a : A ⟶ D} {j : B ⟶ P} {d : D ⟶ P}
    (sq : IsPushout i a j d) (r : B ⟶ A) (hr : i ≫ r = 𝟙 A)
    (H : C(B × I, B)) (hzero : ∀ b, H (b, 0) = b)
    (hone : ∀ b, H (b, 1) = i (r b))
    (hfix : ∀ x t, H (i x, t) = i x) : HomotopyEquivalence d := by
  let l : P ⟶ D := sq.desc (r ≫ a) (𝟙 D) (by simp [← Category.assoc, hr])
  let hb : B ⟶ TopCat.of C(I, P) := TopCat.ofHom (j.hom.comp H).curry
  let hd : D ⟶ TopCat.of C(I, P) :=
    TopCat.ofHom (ContinuousMap.curry ⟨fun p : D × I => d p.1,
      d.hom.continuous.comp continuous_fst⟩)
  have wh : i ≫ hb = a ≫ hd := by
    ext x t
    change j (H (i x, t)) = d (a x)
    rw [hfix]
    exact ConcreteCategory.congr_hom sq.w x
  let K := (sq.desc hb hd wh).hom.uncurry
  have kj (b : B) (t : I) : K (j b, t) = j (H (b, t)) := by
    exact congrArg (fun q : C(I, P) => q t)
      (ConcreteCategory.congr_hom (sq.inl_desc hb hd wh) b)
  have kd (x : D) (t : I) : K (d x, t) = d x := by
    exact congrArg (fun q : C(I, P) => q t)
      (ConcreteCategory.congr_hom (sq.inr_desc hb hd wh) x)
  refine ⟨l.hom, ?_, ?_⟩
  · have h : d ≫ l = 𝟙 D := sq.inr_desc _ _ _
    rw [← TopCat.hom_comp, h, TopCat.hom_id]
  · have e₀ : TopCat.ofHom (K.comp ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩) =
        (𝟙 P) := by
      apply sq.hom_ext
      · ext b
        exact (kj b 0).trans (congrArg j (hzero b))
      · ext x
        exact kd x 0
    have e₁ : TopCat.ofHom (K.comp ⟨fun x => (x, 1), continuous_id.prodMk continuous_const⟩) =
        l ≫ d := by
      apply sq.hom_ext
      · ext b
        change K (j b, 1) = d ((j ≫ l) b)
        rw [kj, hone, sq.inl_desc]
        exact ConcreteCategory.congr_hom sq.w (r b)
      · ext x
        change K (d x, 1) = d ((d ≫ l) x)
        rw [kd, sq.inr_desc]
        rfl
    refine ⟨(P202Specs.Topology.squareHomotopy (ContinuousMap.id P) (d.hom.comp l.hom) K
      (fun x => ConcreteCategory.congr_hom e₀ x)
      (fun x => ConcreteCategory.congr_hom e₁ x)).symm⟩

private theorem realizedEquivalence_of_pushout {A B D P : SSet.{u}}
    {i : A ⟶ B} {a : A ⟶ D} {j : B ⟶ P} {d : D ⟶ P} [Mono i]
    (sq : IsPushout i a j d) (hi : RealizedEquivalence i) : RealizedEquivalence d := by
  obtain ⟨r, H, hr, hzero, hone, hfix⟩ := realizedStrongDeformation i hi
  exact pushoutEquivalence_of_deformation (realization.map_isPushout sq) r hr H hzero hone hfix

/-- The union of two simplicial subsets with the given intersection maps
monomorphically into their common ambient simplicial set. -/
private theorem mono_pushoutDesc_of_isPullback {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (sq : IsPullback f g i j) [Mono i] [Mono j] :
    Mono (pushout.desc i j sq.w) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj n
  apply Types.mono_of_isPushout_of_isPullback ((IsPushout.of_hasPushout f g).map E)
    (sq.map E) (k := E.map (pushout.desc i j sq.w))
  · rw [← E.map_comp, pushout.inl_desc]
  · rw [← E.map_comp, pushout.inr_desc]
  · intro x y _ _ h
    exact injective_of_mono (j.app n) h

/-- Comparison for maps of simplicial pushout squares with three monic
comparisons and a pullback on the inclusion side. -/
private theorem realizedEquivalence_of_pushout_mono_comparison
    {A B D P A' B' D' P' : SSet.{u}}
    {i : A ⟶ B} {a : A ⟶ D} {b : B ⟶ P} {d : D ⟶ P}
    {i' : A' ⟶ B'} {a' : A' ⟶ D'} {b' : B' ⟶ P'} {d' : D' ⟶ P'}
    (sq : IsPushout i a b d) (sq' : IsPushout i' a' b' d')
    {α : A ⟶ A'} {β : B ⟶ B'} {γ : D ⟶ D'} {p : P ⟶ P'}
    [Mono α] [Mono β] [Mono γ] [Mono i']
    (hb : IsPullback i α β i') (ha : a ≫ γ = α ≫ a')
    (hpB : b ≫ p = β ≫ b') (hpD : d ≫ p = γ ≫ d')
    (hα : RealizedEquivalence α) (hβ : RealizedEquivalence β) (hγ : RealizedEquivalence γ) :
    RealizedEquivalence p := by
  let L := pushout i α
  let lB : B ⟶ L := pushout.inl i α
  let lA : A' ⟶ L := pushout.inr i α
  let k : L ⟶ B' := pushout.desc β i' hb.w
  let W := pushout d γ
  let wP : P ⟶ W := pushout.inl d γ
  let wD : D' ⟶ W := pushout.inr d γ
  let sqL : IsPushout i α lB lA := IsPushout.of_hasPushout i α
  let sqW : IsPushout d γ wP wD := IsPushout.of_hasPushout d γ
  have hkB : lB ≫ k = β := pushout.inl_desc _ _ _
  have hkA : lA ≫ k = i' := pushout.inr_desc _ _ _
  let : Mono k := mono_pushoutDesc_of_isPullback hb
  have hlB := realizedEquivalence_of_pushout sqL.flip hα
  have hk : RealizedEquivalence k := by
    apply homotopyEquivalence_of_comp_left hlB
    rw [← Functor.map_comp, hkB]
    exact hβ
  have hwP := realizedEquivalence_of_pushout sqW.flip hγ
  have houter := sq.paste_vert sqW
  rw [ha] at houter
  let q : L ⟶ W := sqL.desc (b ≫ wP) (a' ≫ wD) (by rw [houter.w, Category.assoc])
  have sqLA : IsPushout lA a' q wD := houter.of_top' sqL
  have hout' : IsPushout (lA ≫ k) a' b' d' := hkA.symm ▸ sq'
  let w : W ⟶ P' :=
    sqLA.desc (k ≫ b') d' (by rw [← Category.assoc, hkA, sq'.w])
  have sqFin : IsPushout k q b' w := hout'.of_left' sqLA
  have hw := realizedEquivalence_of_pushout sqFin hk
  have hp : p = wP ≫ w := by
    apply sq.hom_ext
    · have hqB : lB ≫ q = b ≫ wP := sqL.inl_desc _ _ _
      rw [hpB, ← Category.assoc, ← hqB, Category.assoc,
        ← sqFin.w, ← Category.assoc, hkB]
    · have hwD : wD ≫ w = d' := sqLA.inr_desc _ _ _
      rw [hpD, ← Category.assoc, sqW.w, Category.assoc, hwD]
  rw [hp]
  change HomotopyEquivalence (realization.map (wP ≫ w))
  rw [Functor.map_comp]
  exact homotopyEquivalence_comp hwP hw

namespace ComparisonCylinder

private abbrev Interval : SSet.{u} := Δ[1]

private def endpoint (j : Fin 2) (n : SimplexCategoryᵒᵖ) : Interval.{u}.obj n :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋1⦌ j)

private theorem endpoint_map (j : Fin 2) {n m : SimplexCategoryᵒᵖ} (k : n ⟶ m) :
    Interval.map k (endpoint j n) = endpoint j m := by
  rw [endpoint, SSet.stdSimplex.map_objEquiv_symm, endpoint]
  rfl

private theorem endpoint_ne (n : SimplexCategoryᵒᵖ) :
    endpoint.{u} 0 n ≠ endpoint 1 n := by
  intro h
  have he := congrArg (fun p => (SSet.stdSimplex.objEquiv p).toOrderHom 0) h
  exact (by decide : (0 : Fin 2) ≠ 1) he

private abbrev Pieces (X Y : SSet.{u}) (n : SimplexCategoryᵒᵖ) :=
  (X.obj n × {t : Interval.{u}.obj n // t ≠ endpoint 1 n}) ⊕ Y.obj n

private def pack {X Y : SSet.{u}} (f : X ⟶ Y) {n : SimplexCategoryᵒᵖ}
    (x : X.obj n) (t : Interval.{u}.obj n) : Pieces X Y n :=
  if ht : t = endpoint 1 n then Sum.inr (f.app n x) else Sum.inl (x, ⟨t, ht⟩)

private def restrictPieces {X Y : SSet.{u}} (f : X ⟶ Y)
    {n m : SimplexCategoryᵒᵖ} (k : n ⟶ m) : Pieces X Y n → Pieces X Y m :=
  Sum.elim (fun p => pack f (X.map k p.1) (Interval.map k p.2.val)) (fun y => Sum.inr (Y.map k y))

private theorem restrictPieces_pack {X Y : SSet.{u}} (f : X ⟶ Y)
    {n m : SimplexCategoryᵒᵖ} (k : n ⟶ m) (x : X.obj n) (t : Interval.{u}.obj n) :
    restrictPieces f k (pack f x t) = pack f (X.map k x) (Interval.map k t) := by
  by_cases ht : t = endpoint 1 n
  · subst t
    simp [pack, restrictPieces, endpoint_map, NatTrans.naturality_apply]
  · simp only [pack, dite_eq_right ht, restrictPieces, Sum.elim_inl]

/-- The ordinary simplicial mapping cylinder, written degreewise using
the complement of the top endpoint and the target simplices. -/
private def obj {X Y : SSet.{u}} (f : X ⟶ Y) : SSet.{u} where
  obj n := Pieces X Y n
  map k := ↾restrictPieces f k
  map_id n := by
    apply ConcreteCategory.hom_ext
    rintro (⟨x, t⟩ | y)
    · change pack f (X.map (𝟙 n) x) (Interval.map (𝟙 n) t.val) = Sum.inl (x, t)
      simp [pack, t.property]
    · change Sum.inr (Y.map (𝟙 n) y) = Sum.inr y
      simp
  map_comp k l := by
    apply ConcreteCategory.hom_ext
    rintro (⟨x, t⟩ | y)
    · change pack f (X.map (k ≫ l) x) (Interval.map (k ≫ l) t.val) =
        restrictPieces f l (pack f (X.map k x) (Interval.map k t.val))
      rw [restrictPieces_pack, Functor.map_comp_apply, Functor.map_comp_apply]
    · change Sum.inr (Y.map (k ≫ l) y) = Sum.inr (Y.map l (Y.map k y))
      rw [Functor.map_comp_apply]

private def top {X Y : SSet.{u}} (f : X ⟶ Y) : Y ⟶ obj f where
  app _ := ↾Sum.inr
  naturality _ _ _ := rfl

private def cylinder {X Y : SSet.{u}} (f : X ⟶ Y) : X ⊗ Interval ⟶ obj f where
  app _ := ↾fun p => pack f p.1 p.2
  naturality n m k := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, t⟩
    exact (restrictPieces_pack f k x t).symm

private def bottom {X Y : SSet.{u}} (f : X ⟶ Y) : X ⟶ obj f :=
  SSet.ι₀ ≫ cylinder f

private theorem endpoint_app {X : SSet.{u}} (n : SimplexCategoryᵒᵖ) (x : X.obj n) :
    ((SSet.ι₀.app n x).2 = endpoint 0 n) ∧ ((SSet.ι₁.app n x).2 = endpoint 1 n) := by
  obtain ⟨⟨m⟩⟩ := n
  exact ⟨rfl, rfl⟩

private theorem bottom_app {X Y : SSet.{u}} (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ)
    (x : X.obj n) :
    (bottom f).app n x = Sum.inl (x, ⟨endpoint 0 n, endpoint_ne n⟩) := by
  change pack f x (SSet.ι₀.app n x).2 = _
  rw [(endpoint_app n x).1, pack, dite_eq_right (endpoint_ne n)]

private theorem top_pushout_condition {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.ι₁ ≫ cylinder f = f ≫ top f := by
  ext n : 1
  apply ConcreteCategory.hom_ext
  intro x
  change pack f x (SSet.ι₁.app n x).2 = Sum.inr (f.app n x)
  rw [(endpoint_app n x).2, pack, dite_eq_left rfl]

private def desc {X Y Z : SSet.{u}} (f : X ⟶ Y) (a : X ⊗ Interval ⟶ Z) (b : Y ⟶ Z)
    (w : SSet.ι₁ ≫ a = f ≫ b) : obj f ⟶ Z where
  app n := ↾(Sum.elim (fun p => a.app n (p.1, p.2.val)) (b.app n))
  naturality n m k := by
    apply ConcreteCategory.hom_ext
    rintro (⟨x, t⟩ | y)
    · let x' := X.map k x
      let t' := Interval.map k t.val
      let z : (X ⊗ Interval).obj n := (x, t.val)
      have ha : a.app m (x', t') = Z.map k (a.app n z) := by
        exact NatTrans.naturality_apply a k z
      change Sum.elim (fun p => a.app m (p.1, p.2.val)) (b.app m) (pack f x' t') =
        Z.map k (a.app n (x, t.val))
      rw [← ha]
      by_cases he : t' = endpoint 1 m
      · rw [he, pack, dite_eq_left rfl]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app w m) x').symm.trans
          (congrArg (a.app m) (Prod.ext rfl (endpoint_app m x').2))
      · rw [pack, dite_eq_right he]
        rfl
    · exact NatTrans.naturality_apply b k y

private theorem pushout {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsPushout SSet.ι₁ f (cylinder f) (top f) := by
  refine IsPushout.of_isColimit
    (c := PushoutCocone.mk _ _ (top_pushout_condition f)) ?_
  refine PushoutCocone.IsColimit.mk (top_pushout_condition f)
    (fun s => desc f s.inl s.inr s.condition) ?_ ?_ ?_
  · intro s
    ext n : 1
    apply ConcreteCategory.hom_ext
    rintro ⟨x, t⟩
    change Sum.elim (fun p => s.inl.app n (p.1, p.2.val)) (s.inr.app n) (pack f x t) =
      s.inl.app n (x, t)
    by_cases he : t = endpoint 1 n
    · rw [he, pack, dite_eq_left rfl]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) x).symm.trans
        (congrArg (s.inl.app n) (Prod.ext rfl (endpoint_app n x).2))
    · rw [pack, dite_eq_right he]
      rfl
  · intro s
    rfl
  · intro s g hgC hgT
    ext n : 1
    apply ConcreteCategory.hom_ext
    rintro (⟨x, t⟩ | y)
    · have he := ConcreteCategory.congr_hom (NatTrans.congr_app hgC n) (show (X ⊗ Interval).obj n from (x, t.val))
      change g.app n (pack f x t.val) = _ at he
      rw [pack, dite_eq_right t.property] at he
      exact he
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hgT n) y

private def retract {X Y : SSet.{u}} (f : X ⟶ Y) : obj f ⟶ Y :=
  (pushout f).desc (fst X Interval ≫ f) (𝟙 Y) (by simp)

private theorem top_retract {X Y : SSet.{u}} (f : X ⟶ Y) :
    top f ≫ retract f = 𝟙 Y := (pushout f).inr_desc _ _ _

private theorem bottom_retract {X Y : SSet.{u}} (f : X ⟶ Y) :
    bottom f ≫ retract f = f := by
  rw [bottom, Category.assoc, retract, IsPushout.inl_desc, ← Category.assoc, SSet.ι₀_fst]
  exact Category.id_comp f

section CylinderMap

variable {X Y X' Y' : SSet.{u}} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ g)

private def mapPieces (n : SimplexCategoryᵒᵖ) : Pieces X Y n → Pieces X' Y' n :=
  Sum.elim (fun p => Sum.inl (a.app n p.1, p.2)) (fun y => Sum.inr (b.app n y))

include w in
private theorem mapPieces_pack {n : SimplexCategoryᵒᵖ}
    (x : X.obj n) (t : Interval.{u}.obj n) :
    mapPieces a b n (pack f x t) = pack g (a.app n x) t := by
  by_cases ht : t = endpoint 1 n
  · simpa [pack, ht, mapPieces] using
      congrArg (fun y => (Sum.inr y : Pieces X' Y' n))
        (ConcreteCategory.congr_hom (NatTrans.congr_app w n) x)
  · simp [pack, ht, mapPieces]

private def map (w : f ≫ b = a ≫ g) : obj f ⟶ obj g where
  app n := ↾mapPieces a b n
  naturality n m k := by
    apply ConcreteCategory.hom_ext
    rintro (⟨x, t⟩ | y)
    · change mapPieces a b m (pack f (X.map k x) (Interval.map k t.val)) =
        pack g (X'.map k (a.app n x)) (Interval.map k t.val)
      rw [mapPieces_pack a b w, NatTrans.naturality_apply]
    · exact congrArg Sum.inr (NatTrans.naturality_apply b k y)

private theorem top_map : top f ≫ map a b w = b ≫ top g := rfl

private theorem cylinder_map :
    cylinder f ≫ map a b w = (a ▷ Interval) ≫ cylinder g := by
  ext n : 1
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  exact mapPieces_pack a b w x t

private theorem bottom_map : bottom f ≫ map a b w = a ≫ bottom g := by
  unfold bottom
  rw [Category.assoc, cylinder_map, ← Category.assoc, SSet.ι₀_comp, Category.assoc]

private theorem retract_natural : map a b w ≫ retract g = retract f ≫ b := by
  have hcF : cylinder f ≫ retract f = fst X Interval ≫ f := (pushout f).inl_desc _ _ _
  have hcG : cylinder g ≫ retract g = fst X' Interval ≫ g := (pushout g).inl_desc _ _ _
  apply (pushout f).hom_ext
  · simp only [← Category.assoc, cylinder_map]
    rw [Category.assoc, hcG, ← Category.assoc, whiskerRight_fst, hcF, Category.assoc,
      Category.assoc, w]
  · rw [← Category.assoc, top_map, Category.assoc, top_retract, Category.comp_id,
      ← Category.assoc, top_retract, Category.id_comp]

private instance [Mono a] [Mono b] : Mono (map a b w) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  rintro (⟨x, t⟩ | y) (⟨x', t'⟩ | y') h
  · change Sum.inl (a.app n x, t) = (Sum.inl (a.app n x', t') : Pieces X' Y' n) at h
    obtain ⟨hx, rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
    rw [injective_of_mono (a.app n) hx]
  · cases h
  · cases h
  · exact congrArg Sum.inr (injective_of_mono (b.app n) (Sum.inr.inj h))

private theorem isPullback_bottom :
    IsPullback a (bottom f) (bottom g) (map a b w) := by
  refine ⟨⟨(bottom_map a b w).symm⟩, ⟨evaluationJointlyReflectsLimits _ (fun n => ?_)⟩⟩
  refine (isLimitMapConePullbackConeEquiv ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n) _).symm ?_
  apply IsPullback.isLimit
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app (bottom_map a b w).symm n, ?_, ?_⟩
  · intro x y h
    have he := h.2
    change (bottom f).app n x = (bottom f).app n y at he
    rw [bottom_app, bottom_app] at he
    exact (Prod.mk.inj (Sum.inl.inj he)).1
  · rintro x (⟨y, t⟩ | y) h
    · change (bottom g).app n x = (Sum.inl (a.app n y, t) : Pieces X' Y' n) at h
      rw [bottom_app] at h
      obtain ⟨hx, ht⟩ := Prod.mk.inj (Sum.inl.inj h)
      exact ⟨y, hx.symm, (bottom_app f n y).trans (congrArg (fun t' => Sum.inl (y, t')) ht)⟩
    · change (bottom g).app n x = (Sum.inr (b.app n y) : Pieces X' Y' n) at h
      rw [bottom_app] at h
      cases h

private theorem isPullback_top :
    IsPullback b (top f) (top g) (map a b w) := by
  refine ⟨⟨(top_map a b w).symm⟩, ⟨evaluationJointlyReflectsLimits _ (fun n => ?_)⟩⟩
  refine (isLimitMapConePullbackConeEquiv ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n) _).symm ?_
  apply IsPullback.isLimit
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app (top_map a b w).symm n, ?_, ?_⟩
  · exact fun x y h => Sum.inr.inj h.2
  · rintro x (⟨y, t⟩ | y) h
    · cases h
    · exact ⟨y, (Sum.inr.inj h).symm, rfl⟩

end CylinderMap

private instance {X Y : SSet.{u}} (f : X ⟶ Y) : Mono (bottom f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x y h
  rw [bottom_app, bottom_app] at h
  exact (Prod.mk.inj (Sum.inl.inj h)).1

private instance {X Y : SSet.{u}} (f : X ⟶ Y) : Mono (top f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  exact Sum.inr_injective

private def cylinderCoordinates (X : SSet.{u}) :
    C(realization.obj (X ⊗ Δ[1]), I × realization.obj X) :=
  ⟨fun p => ((SSet.stdSimplex.toTopObjIsoI.hom
      (realization.map (snd X Δ[1]) p)).down, realization.map (fst X Δ[1]) p),
    (continuous_uliftDown.comp
      (SSet.stdSimplex.toTopObjIsoI.hom.hom.continuous.comp
        (realization.map (snd X Δ[1])).hom.continuous)).prodMk
      (realization.map (fst X Δ[1])).hom.continuous⟩

open private productInverse productInverseCurried productInverse_endpoint
  productInverse_projection productProjection intervalVertex_one
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private def realizeCylinder (X : SSet.{u}) :
    C(I × realization.obj X, realization.obj (X ⊗ Δ[1])) := by
  let : LocallyCompactSpace (realization.obj (Δ[1] : SSet.{u})) :=
    (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).locallyCompactSpace_iff.mpr inferInstance
  have hc : Continuous (productInverse (X := X) (Y := Δ[1])) :=
    ContinuousMap.continuous_uncurry_of_continuous (productInverseCurried X Δ[1])
  exact ⟨fun p => productInverse (p.2, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up p.1)),
    hc.comp (continuous_snd.prodMk
      (SSet.stdSimplex.toTopObjIsoI.inv.hom.continuous.comp
        (continuous_uliftUp.comp continuous_fst)))⟩

private theorem cylinderCoordinates_injective (X : SSet.{u}) :
    Function.Injective (cylinderCoordinates X) := by
  intro a b h
  apply (productInverse_projection X Δ[1]).injective
  apply Prod.ext
  · exact congrArg Prod.snd h
  · apply (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).injective
    exact ULift.ext (congrArg Prod.fst h)

private theorem cylinderCoordinates_realizeCylinder (X : SSet.{u}) (p : I × realization.obj X) :
    cylinderCoordinates X (realizeCylinder X p) = p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨e, he⟩ := realizationProduct X Δ[1]
  let j : realization.obj X × realization.obj (Δ[1] : SSet.{u}) :=
    (y, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up x))
  have hj : productProjection X Δ[1] (productInverse j) = j := by
    obtain ⟨z, hz⟩ := (TopCat.homeoOfIso e).surjective j
    change e.hom z = j at hz
    rw [he] at hz
    change productProjection X Δ[1] z = j at hz
    rw [← hz, productInverse_projection]
  apply Prod.ext
  · change (SSet.stdSimplex.toTopObjIsoI.hom
      (realization.map (snd X Δ[1]) (productInverse j))).down = x
    rw [show realization.map (snd X Δ[1]) (productInverse j) = j.2 from
      congrArg Prod.snd hj]
    change (SSet.stdSimplex.toTopObjIsoI.hom
      (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up x))).down = x
    rw [← TopCat.comp_app, Iso.inv_hom_id]
    rfl
  · exact congrArg Prod.fst hj

private theorem realizeCylinder_one (X : SSet.{u}) (z : realization.obj X) :
    realizeCylinder X (1, z) = realization.map SSet.ι₁ z := by
  change productInverse (z, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 1)) = _
  rw [← intervalVertex_one, productInverse_endpoint]
  rfl

private theorem endpoint_equivalence (X : SSet.{u}) :
    RealizedEquivalence (SSet.ι₁ : X ⟶ X ⊗ Interval) := by
  let r := (realization.map (fst X Interval)).hom
  refine ⟨r, ?_, ?_⟩
  · have h : realization.map SSet.ι₁ ≫ realization.map (fst X Interval) =
        𝟙 (realization.obj X) := by rw [← Functor.map_comp, SSet.ι₁_fst, CategoryTheory.Functor.map_id]
    rw [← TopCat.hom_comp, h, TopCat.hom_id]
  · have hcont : Continuous (fun p : I × realization.obj (X ⊗ Interval) =>
        (max p.1 (cylinderCoordinates X p.2).1, (cylinderCoordinates X p.2).2)) :=
      (continuous_fst.max ((cylinderCoordinates X).continuous.fst.comp continuous_snd)).prodMk
        ((cylinderCoordinates X).continuous.snd.comp continuous_snd)
    refine ⟨ContinuousMap.Homotopy.symm
      { toContinuousMap := ⟨_, (realizeCylinder X).continuous.comp hcont⟩
        map_zero_left := ?_
        map_one_left := ?_ }⟩
    · intro p
      change realizeCylinder X (max 0 (cylinderCoordinates X p).1, (cylinderCoordinates X p).2) = p
      rw [max_eq_right (show 0 ≤ (cylinderCoordinates X p).1 from bot_le)]
      apply cylinderCoordinates_injective
      exact cylinderCoordinates_realizeCylinder X _
    · intro p
      change realizeCylinder X (max 1 (cylinderCoordinates X p).1, (cylinderCoordinates X p).2) =
        realization.map SSet.ι₁ (r p)
      rw [max_eq_left (show (cylinderCoordinates X p).1 ≤ 1 from le_top), realizeCylinder_one]
      rfl

private theorem top_equivalence {X Y : SSet.{u}} (f : X ⟶ Y) : RealizedEquivalence (top f) := by
  let : Mono (SSet.ι₁ : X ⟶ X ⊗ Interval) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    exact fun x y h => congrArg Prod.fst h
  exact realizedEquivalence_of_pushout (pushout f) (endpoint_equivalence X)

private theorem retract_equivalence {X Y : SSet.{u}} (f : X ⟶ Y) :
    RealizedEquivalence (retract f) := by
  apply homotopyEquivalence_of_comp_left (top_equivalence f)
  rw [← Functor.map_comp, top_retract, CategoryTheory.Functor.map_id]
  exact homotopyEquivalence_iso (Iso.refl _)

private theorem bottom_equivalence {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : RealizedEquivalence f) : RealizedEquivalence (bottom f) := by
  apply homotopyEquivalence_of_comp_right (retract_equivalence f)
  rw [← Functor.map_comp, bottom_retract]
  exact hf

end ComparisonCylinder

/-- A map of simplicial pushouts along monomorphisms is a realized homotopy
equivalence when each of the three maps of the attaching span is one. -/
private theorem realizedEquivalence_of_pushout_comparison
    {A B D P A' B' D' P' : SSet.{u}}
    {i : A ⟶ B} {a : A ⟶ D} {b : B ⟶ P} {d : D ⟶ P}
    {i' : A' ⟶ B'} {a' : A' ⟶ D'} {b' : B' ⟶ P'} {d' : D' ⟶ P'}
    [Mono i] [Mono i']
    (sq : IsPushout i a b d) (sq' : IsPushout i' a' b' d')
    {α : A ⟶ A'} {β : B ⟶ B'} {γ : D ⟶ D'} {p : P ⟶ P'}
    (hi : i ≫ β = α ≫ i') (ha : a ≫ γ = α ≫ a')
    (hpB : b ≫ p = β ≫ b') (hpD : d ≫ p = γ ≫ d')
    (hα : RealizedEquivalence α) (hβ : RealizedEquivalence β) (hγ : RealizedEquivalence γ) :
    RealizedEquivalence p := by
  let iM := ComparisonCylinder.map i i' hi.symm
  let aM := ComparisonCylinder.map a a' ha.symm
  let Q := pushout iM aM
  let bM : ComparisonCylinder.obj β ⟶ Q := pushout.inl iM aM
  let dM : ComparisonCylinder.obj γ ⟶ Q := pushout.inr iM aM
  let sqM : IsPushout iM aM bM dM := IsPushout.of_hasPushout iM aM
  have bi : i ≫ ComparisonCylinder.bottom β = ComparisonCylinder.bottom α ≫ iM :=
    (ComparisonCylinder.bottom_map i i' hi.symm).symm
  have ba : a ≫ ComparisonCylinder.bottom γ = ComparisonCylinder.bottom α ≫ aM :=
    (ComparisonCylinder.bottom_map a a' ha.symm).symm
  have ti : i' ≫ ComparisonCylinder.top β = ComparisonCylinder.top α ≫ iM :=
    (ComparisonCylinder.top_map i i' hi.symm).symm
  have ta : a' ≫ ComparisonCylinder.top γ = ComparisonCylinder.top α ≫ aM :=
    (ComparisonCylinder.top_map a a' ha.symm).symm
  have ri : iM ≫ ComparisonCylinder.retract β = ComparisonCylinder.retract α ≫ i' :=
    ComparisonCylinder.retract_natural i i' hi.symm
  have ra : aM ≫ ComparisonCylinder.retract γ = ComparisonCylinder.retract α ≫ a' :=
    ComparisonCylinder.retract_natural a a' ha.symm
  let j₀ : P ⟶ Q := sq.desc (ComparisonCylinder.bottom β ≫ bM)
    (ComparisonCylinder.bottom γ ≫ dM) (by
      rw [← Category.assoc, bi, Category.assoc, sqM.w, ← Category.assoc, ← ba, Category.assoc])
  let j₁ : P' ⟶ Q := sq'.desc (ComparisonCylinder.top β ≫ bM)
    (ComparisonCylinder.top γ ≫ dM) (by
      rw [← Category.assoc, ti, Category.assoc, sqM.w, ← Category.assoc, ← ta, Category.assoc])
  let r : Q ⟶ P' := sqM.desc (ComparisonCylinder.retract β ≫ b')
    (ComparisonCylinder.retract γ ≫ d') (by
      rw [← Category.assoc, ri, Category.assoc, sq'.w, ← Category.assoc, ← ra, Category.assoc])
  have h₀ : RealizedEquivalence j₀ :=
    realizedEquivalence_of_pushout_mono_comparison sq sqM
      (ComparisonCylinder.isPullback_bottom i i' hi.symm) ba
      (sq.inl_desc _ _ _) (sq.inr_desc _ _ _)
      (ComparisonCylinder.bottom_equivalence α hα)
      (ComparisonCylinder.bottom_equivalence β hβ)
      (ComparisonCylinder.bottom_equivalence γ hγ)
  have h₁ : RealizedEquivalence j₁ :=
    realizedEquivalence_of_pushout_mono_comparison sq' sqM
      (ComparisonCylinder.isPullback_top i i' hi.symm) ta
      (sq'.inl_desc _ _ _) (sq'.inr_desc _ _ _)
      (ComparisonCylinder.top_equivalence α)
      (ComparisonCylinder.top_equivalence β)
      (ComparisonCylinder.top_equivalence γ)
  have h₁r : j₁ ≫ r = 𝟙 P' := by
    apply sq'.hom_ext
    · rw [← Category.assoc, sq'.inl_desc, Category.assoc, sqM.inl_desc,
        ← Category.assoc, ComparisonCylinder.top_retract, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, sq'.inr_desc, Category.assoc, sqM.inr_desc,
        ← Category.assoc, ComparisonCylinder.top_retract, Category.id_comp, Category.comp_id]
  have hr : RealizedEquivalence r := by
    apply homotopyEquivalence_of_comp_left h₁
    rw [← Functor.map_comp, h₁r, CategoryTheory.Functor.map_id]
    exact homotopyEquivalence_iso (Iso.refl _)
  have h₀r : j₀ ≫ r = p := by
    apply sq.hom_ext
    · rw [← Category.assoc, sq.inl_desc, Category.assoc, sqM.inl_desc,
        ← Category.assoc, ComparisonCylinder.bottom_retract, hpB]
    · rw [← Category.assoc, sq.inr_desc, Category.assoc, sqM.inr_desc,
        ← Category.assoc, ComparisonCylinder.bottom_retract, hpD]
  change HomotopyEquivalence (realization.map p)
  rw [← h₀r, Functor.map_comp]
  exact homotopyEquivalence_comp h₀ hr

private def sigmaMap {J : Type u} {U V : J → TopCat.{u}}
    (f : ∀ j, C(U j, V j)) : C((Σ j, U j), (Σ j, V j)) :=
  ContinuousMap.sigma (fun j => (ContinuousMap.sigmaMk j).comp (f j))

private theorem sigmaMap_homotopic {J : Type u} {U V : J → TopCat.{u}}
    {f g : ∀ j, C(U j, V j)} (h : ∀ j, (f j).Homotopic (g j)) :
    (sigmaMap f).Homotopic (sigmaMap g) := by
  let H (j : J) := Classical.choice (h j)
  let K (j : J) : C(U j, C(I, (Σ j, V j))) :=
    ContinuousMap.curry ((ContinuousMap.sigmaMk j).comp
      ((H j).toContinuousMap.comp ContinuousMap.prodSwap))
  let L := (ContinuousMap.sigma K).uncurry
  refine ⟨P202Specs.Topology.squareHomotopy (sigmaMap f) (sigmaMap g) L ?_ ?_⟩
  · rintro ⟨j, x⟩
    exact congrArg (Sigma.mk j) ((H j).apply_zero x)
  · rintro ⟨j, x⟩
    exact congrArg (Sigma.mk j) ((H j).apply_one x)

private theorem sigmaMap_equivalence {J : Type u} {U V : J → TopCat.{u}}
    (f : ∀ j, U j ⟶ V j) (h : ∀ j, HomotopyEquivalence (f j)) :
    HomotopyEquivalence (TopCat.ofHom (sigmaMap fun j => (f j).hom)) := by
  choose g h₁ h₂ using h
  refine ⟨sigmaMap g, ?_, ?_⟩
  · have he : sigmaMap (fun j => ContinuousMap.id (U j)) = ContinuousMap.id (Σ j, U j) := by
      apply ContinuousMap.ext
      rintro ⟨j, x⟩
      rfl
    rw [← he]
    exact sigmaMap_homotopic (f := fun j => (g j).comp (f j).hom) h₁
  · have he : sigmaMap (fun j => ContinuousMap.id (V j)) = ContinuousMap.id (Σ j, V j) := by
      apply ContinuousMap.ext
      rintro ⟨j, x⟩
      rfl
    rw [← he]
    exact sigmaMap_homotopic (f := fun j => (f j).hom.comp (g j)) h₂

private theorem homotopyEquivalence_of_cofans {J : Type u} {U V : J → TopCat.{u}}
    {L M : TopCat.{u}} (a : ∀ j, U j ⟶ L) (b : ∀ j, V j ⟶ M)
    (ha : IsColimit (Cofan.mk L a)) (hb : IsColimit (Cofan.mk M b))
    {p : L ⟶ M} (f : ∀ j, U j ⟶ V j)
    (w : ∀ j, a j ≫ p = f j ≫ b j) (h : ∀ j, HomotopyEquivalence (f j)) :
    HomotopyEquivalence p := by
  let e : L ≅ TopCat.of (Σ j, U j) := ha.coconePointUniqueUpToIso (TopCat.sigmaCofanIsColimit U)
  let e' : M ≅ TopCat.of (Σ j, V j) := hb.coconePointUniqueUpToIso (TopCat.sigmaCofanIsColimit V)
  let F := TopCat.ofHom (sigmaMap fun j => (f j).hom)
  have he (j : J) : a j ≫ e.hom = TopCat.sigmaι U j :=
    ha.comp_coconePointUniqueUpToIso_hom _ (Discrete.mk j)
  have he' (j : J) : b j ≫ e'.hom = TopCat.sigmaι V j :=
    hb.comp_coconePointUniqueUpToIso_hom _ (Discrete.mk j)
  have hp : p ≫ e'.hom = e.hom ≫ F := by
    apply Cofan.IsColimit.hom_ext ha
    intro j
    change a j ≫ _ = a j ≫ _
    rw [← Category.assoc, w, Category.assoc, he', ← Category.assoc, he]
    rfl
  apply homotopyEquivalence_of_comp_right (homotopyEquivalence_iso e')
  rw [hp]
  exact homotopyEquivalence_comp (homotopyEquivalence_iso e) (sigmaMap_equivalence f h)

private theorem realized_commutativity {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (h : f ≫ i = g ≫ j) :
    realization.map f ≫ realization.map i = realization.map g ≫ realization.map j :=
  (realization.map_comp f i).symm.trans ((congrArg realization.map h).trans (realization.map_comp g j))

private theorem projection_equivalence_coproduct {J : Type u} (X : J → SSet.{u})
    (h : ∀ j, RealizedEquivalence (projection (X j))) :
    RealizedEquivalence (projection (∐ X)) := by
  let F := functor ⋙ realization
  exact homotopyEquivalence_of_cofans
    (fun j => F.map (Sigma.ι X j)) (fun j => realization.map (Sigma.ι X j))
    (isColimitOfHasCoproductOfPreservesColimit F X)
    (isColimitOfHasCoproductOfPreservesColimit realization X)
    (fun j => realization.map (projection (X j))) (fun j => by
      have e : functor.map (Sigma.ι X j) ≫ projection (∐ X) =
          projection (X j) ≫ Sigma.ι X j := projectionNatTrans.naturality (Sigma.ι X j)
      exact realized_commutativity e)
    h

private theorem contractibleSpace_standardSimplex (n : SimplexCategory) :
    ContractibleSpace (realization.obj (SSet.stdSimplex.{u}.obj n)) := by
  let D := StdSimplex ℝ (Fin (n.len + 1))
  let z : D := StdSimplex.single 0
  let : ContractibleSpace D := (contractible_iff_id_nullhomotopic _).mpr <| by
    let F (p : I × D) : D := convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) p.2 z
    have hF : Continuous F := by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
      have he (p : I × D) : (F p).weights =
          (1 - (p.1 : ℝ)) • p.2.weights + (p.1 : ℝ) • z.weights :=
        StdSimplex.weights_convexCombPair p.2 z _ _ _ _ _
      unfold Function.comp
      apply continuous_pi
      intro j
      simp only [he, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((StdSimplex.continuous_weights_apply ℝ j).comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    exact ⟨z, ⟨⟨⟨F, hF⟩, by intro p; simp [F], by intro p; simp [F]⟩⟩⟩
  exact (SimplexCategory.toTopHomeo.{u} n).contractibleSpace

private theorem homotopyEquivalence_of_contractible {A B : TopCat.{u}} (f : A ⟶ B)
    [ContractibleSpace A] [ContractibleSpace B] : HomotopyEquivalence f := by
  have coincide {T C : TopCat.{u}} [ContractibleSpace C] (p q : C(T, C)) : p.Homotopic q := by
    obtain ⟨z, hz⟩ := id_nullhomotopic C
    have hp := hz.comp (ContinuousMap.Homotopic.refl p)
    have hq := hz.comp (ContinuousMap.Homotopic.refl q)
    have hp' : p.Homotopic (ContinuousMap.const _ z) := by simpa using hp
    have hq' : q.Homotopic (ContinuousMap.const _ z) := by simpa using hq
    exact hp'.trans hq'.symm
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit A
  exact ⟨ContinuousMap.const _ (e.invFun ()), coincide _ _, coincide _ _⟩

private theorem projection_equivalence_standardSimplex (n : SimplexCategory) :
    RealizedEquivalence (projection (SSet.stdSimplex.{u}.obj n)) := by
  let := contractibleSpace_fatStandardSimplex.{u} n
  let := contractibleSpace_standardSimplex.{u} n
  exact homotopyEquivalence_of_contractible _

private theorem empty_realization_of_dimension_zero (X : SSet.{u}) [X.HasDimensionLT 0] :
    IsEmpty (realization.obj X) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨⟨n⟩, a, t, h⟩ := exists_simplexMap_eq X x
  obtain ⟨m, f, hf, b, hb⟩ := X.exists_nonDegenerate a
  exact Nat.not_lt_zero m (X.dim_lt_of_nonDegenerate b 0)

private theorem projection_equivalence_dimension_zero (X : SSet.{u}) [X.HasDimensionLT 0] :
    RealizedEquivalence (projection X) := by
  let := empty_realization_of_dimension_zero X
  let : IsEmpty (realization.obj (completion X)) :=
    ⟨fun x => isEmptyElim (realization.map (projection X) x)⟩
  let r : C(realization.obj X, realization.obj (completion X)) :=
    ⟨isEmptyElim, continuous_iff_continuousAt.mpr (fun x => isEmptyElim x)⟩
  refine ⟨r, ?_, ?_⟩
  · have h : r.comp (realization.map (projection X)).hom = ContinuousMap.id _ := by
      ext x
      exact isEmptyElim x
    rw [h]
  · have h : (realization.map (projection X)).hom.comp r = ContinuousMap.id _ := by
      ext x
      exact isEmptyElim x
    rw [h]

private theorem hasDimensionLT_skeleton (X : SSet.{u}) (n : ℕ) :
    SSet.HasDimensionLT (X.skeleton n : SSet.{u}) n := by
  refine ⟨fun m hm => ?_⟩
  ext a
  simp only [Set.top_eq_univ, Set.mem_univ, iff_true, SSet.mem_degenerate_iff_notMem_nonDegenerate]
  intro h
  have ha := (SSet.Subcomplex.mem_nonDegenerate_iff (X.skeleton n) a).mp h
  exact (Nat.not_lt_of_ge hm) ((X.mem_skeleton_obj_iff_of_nonDegenerate ⟨a.val, ha⟩ n).mp a.property)

private theorem skeleton_eq_top_of_dimension (X : SSet.{u}) (n : ℕ) [X.HasDimensionLT n] :
    X.skeleton n = ⊤ := by
  rw [← top_le_iff, SSet.Subcomplex.le_iff_contains_nonDegenerate]
  intro m a _
  exact X.mem_skeleton a.val (X.dim_lt_of_nonDegenerate a n)

private theorem projection_equivalence_of_iso {X Y : SSet.{u}} (e : X ≅ Y)
    (h : RealizedEquivalence (projection X)) : RealizedEquivalence (projection Y) := by
  apply homotopyEquivalence_of_comp_left (homotopyEquivalence_iso (realization.mapIso (functor.mapIso e)))
  have hnat : functor.map e.hom ≫ projection Y = projection X ≫ e.hom :=
    projectionNatTrans.naturality e.hom
  have he : realization.map (functor.map e.hom) ≫ realization.map (projection Y) =
      realization.map (projection X) ≫ realization.map e.hom :=
    realized_commutativity hnat
  change HomotopyEquivalence (realization.map (functor.map e.hom) ≫ realization.map (projection Y))
  rw [he]
  exact homotopyEquivalence_comp h (homotopyEquivalence_iso (realization.mapIso e))

open SSet.relativeCellComplexOfMono in
private theorem projection_equivalence_of_dimension (n : ℕ) (X : SSet.{u}) [X.HasDimensionLT n] :
    RealizedEquivalence (projection X) := by
  induction n generalizing X with
  | zero => exact projection_equivalence_dimension_zero X
  | succ n ih =>
    let i : ((⊥ : X.Subcomplex) : SSet.{u}) ⟶ X := SSet.Subcomplex.ι _
    have hrange : SSet.Subcomplex.range i = ⊥ := by
      ext m x
      simp [i, SSet.Subcomplex.range]
    have hs (k : ℕ) : SSet.skeletonOfMono i k = X.skeleton k := by
      change SSet.Subcomplex.range i ⊔ X.skeleton k = X.skeleton k
      rw [hrange, bot_sup_eq]
    let := hasDimensionLT_skeleton X n
    have h₀ : RealizedEquivalence (projection (SSet.skeletonOfMono i n : SSet.{u})) :=
      projection_equivalence_of_iso (SSet.Subcomplex.eqToIso (hs n).symm) (ih (X.skeleton n))
    have hA : RealizedEquivalence (projection (sigmaBoundary i n)) :=
      projection_equivalence_coproduct _ (fun _ => ih (∂Δ[n] : SSet.{u}))
    have hB : RealizedEquivalence (projection (sigmaStdSimplex i n)) :=
      projection_equivalence_coproduct _ (fun _ => projection_equivalence_standardSimplex ⦋n⦌)
    have sq := (isPushout i n).flip
    have hP : RealizedEquivalence (projection (SSet.skeletonOfMono i (n + 1) : SSet.{u})) :=
      realizedEquivalence_of_pushout_comparison (functor.map_isPushout sq) sq
        (projectionNatTrans.naturality (l i n)) (projectionNatTrans.naturality (t i n))
        (projectionNatTrans.naturality (b i n)) (projectionNatTrans.naturality (r i n)) hA hB h₀
    let e := SSet.Subcomplex.eqToIso ((hs (n + 1)).trans (skeleton_eq_top_of_dimension X (n + 1))) ≪≫
      SSet.Subcomplex.topIso X
    exact projection_equivalence_of_iso e hP

/-- On every finite simplicial set the actual fat projection realizes to a
homotopy equivalence. The skeletal filtration is that of the original set. -/
theorem projection_hasHomotopyInverse (X : SSet.{u}) [X.Finite] :
    HasHomotopyInverse (realization.map (projection X)).hom := by
  obtain ⟨d, hd⟩ := X.hasDimensionLT_of_finite
  exact projection_equivalence_of_dimension d X

/-- A sphere map lifts through the fat projection up to free homotopy. -/
theorem sphere_homotopy_lift : FatProjectionSpec.sphereHomotopyLift.{u} := by
  intro X hX n b
  obtain ⟨g, _, h⟩ := projection_hasHomotopyInverse X
  refine ⟨g.comp b, ?_⟩
  simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
    h.symm.comp (ContinuousMap.Homotopic.refl b)

end Comparison

end FatRealization

end KTheoryFoundations.Topology
