import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseLabelledDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseRectangleMaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseRectangleDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseRectangleCoefficient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseCapEvaluation

noncomputable section
namespace IndexGeometry.TOP08.CollapseCap
open TOP05.Couples P202.Cellular ThomFamily FibreEvaluationSpec SectionModel
open CollapseDualitySpec CollapseOrientationSpec CollapseComparison
open CategoryTheory CellPages.SectionIncidence
open CellPages FibreStableCone
open RectangleSpec (M S Label LSource inclusionAt projection_tag)
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {X U V : TopCat.{u}} {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}

namespace Entries

/-- One of the two possible products of signs occurs at arbitrarily late stages.
The lower bound may be chosen after the sign, in particular after specifying
the section value to be represented. -/
private lemma commonSign {a b : ℕ} (α : ∀ m : ℕ, a ≤ m → ℤˣ) (β : ∀ m : ℕ, b ≤ m → ℤˣ) :
    ∃ s : ℤˣ, ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ ha hb, α m ha * β m hb = s := by
  by_cases h : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ ha hb, α m ha * β m hb = 1
  · exact ⟨1,h⟩
  push Not at h
  obtain ⟨N,hN⟩ := h
  refine ⟨-1,fun L => ?_⟩
  let m := max (max a b) (max N L)
  have ha : a ≤ m := by unfold m; omega
  have hb : b ≤ m := by unfold m; omega
  refine ⟨m,by unfold m; omega,ha,hb,?_⟩
  exact (Int.units_eq_one_or _).resolve_left (hN m (by unfold m; omega) ha hb)

section
variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {hp : Spherical p k} {hq : Spherical q l}
  {op : Orientation p k} {r i : ℤ} (H : Rows G hp hq op (r-i))

/-- The class read from the chosen summand after applying the geometric
projection equals the class read on its labelled factorization. -/
lemma readFactor {x : G.S.C.E r i} (E : Evaluation G r i x) (hs : r ≤ n)
    (t : CellAt X ((n:ℤ)-r).toNat) {T : Sectioned pt.{u}}
    (F : Maps (S n k l i E.m) T) (V : Maps T (stage (projectedTarget q k n r i) E.m))
    (tr : Track (comp (G.O.liftMap (Cut.proj (q := q) (k := k) r t i (by omega)) E.m)
      (renameMap (liftSphere (n+k+l) (-i).toNat E.m) rfl (comp E.output E.collapseMap)))
      (comp V F)) :
    component r i H hs t ((projectOutput G r i).symm E.result) =
      Cut.readCell H hs t (cls (D := sphere (n+k+l+(-i).toNat))
        (E := projectedTarget q k n r i) E.m (comp V F)) := by
  rw [← Cut.read_eq]
  apply congrArg (Cut.readCell H hs t)
  change post G.O _ _ (projectOutput G r i _) = _
  rw [AddEquiv.apply_symm_apply,Evaluation.result,post_cls]
  exact Quot.sound (Move.track (n := E.m) tr)

/-- Evaluate the degree before applying the coefficient. Only the read
classes of the fixed-label maps have to agree. -/
lemma labelledEntry {x : G.S.C.E r i} (E : Evaluation G r i x) (hs : r ≤ n)
    (u : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat)
    (f : Maps (LSource p l n i E.m) (M G i E.m u t))
    (g : Maps (M G i E.m u t) (stage (projectedTarget q k n r i) E.m))
    (tr : Track (comp (G.O.liftMap (Cut.proj (q := q) (k := k) r t i (by omega)) E.m)
      (renameMap (liftSphere (n+k+l) (-i).toNat E.m) rfl (comp E.output E.collapseMap)))
      (comp g (comp f (renameMap (liftSphere (n+k+l) (-i).toNat E.m) rfl E.collapseMap))))
    (hm : 2 ≤ E.m) (src : Source.{u}) (y : H.M.constant) (d : ℤ)
    (hg : ∀ Z : Label G u t, Cut.readCell H hs t
      (cls (D := sphere (n+k+l+(-i).toNat)) (E := projectedTarget q k n r i) E.m
        (comp g (inclusionAt (r := r) i E.m Z))) = y)
    (hd : let b := n+k+l+(-i).toNat
          let w : Maps (S n k l i E.m) (S n k l i E.m) :=
            renameMap (liftSphere (n+k+l) (-i).toNat E.m) rfl
              (comp (RectangleSpec.projection G i E.m u t) (comp f E.collapseMap))
          ∀ z : ThomFamily.R (pointed (S n k l i E.m)) ((b:ℤ)+E.m),
            (push (underlying w) ((b:ℤ)+E.m)).hom z = d • z) :
    component r i H hs t ((projectOutput G r i).symm E.result) = d • y := by
  let b := n+k+l+(-i).toNat
  let F := comp f (renameMap (liftSphere (n+k+l) (-i).toNat E.m) rfl E.collapseMap)
  let π := RectangleSpec.projection G i E.m u t
  let j' := inclusionAt (G := G) (r := r) (u := u) (t := t) i E.m
  have hj : CollapseLabelledDegreeSpec.formulas (Label G u t) (S n k l i E.m) j' π :=
    ⟨fun _ _ => rfl,fun Z z => projection_tag (r := r) Z z⟩
  obtain ⟨compact,hausdorff⟩ := RectangleSpec.labelCompact G u t
  let : CompactSpace (Label G u t) := compact
  let : T2Space (Label G u t) := hausdorff
  refine (readFactor H E hs t F g tr).trans ?_
  refine CollapseLabelledDegree.evaluation G.O G.L (projectedTarget q k n r i)
    b E.m (by omega) (Label G u t) j' π hj F g H.M.constant (Cut.readCell H hs t) y d hg
    (src.generator b E.m)
    (CollapseOrientation.generator_spans CollapseOrientation.frameIso src b E.m) ?_
  have h := hd (src.generator b E.m)
  rw [rename_comp _ rfl rfl,rename_comp _ rfl rfl] at h
  exact h
end
end Entries

/-- The degree and coefficient comparisons use the same model and the same
height. Their signs are chosen before any cell, section value or lift. -/
theorem productEntries : entryCalculation.{u} := by
  intro X U V cw conn n z h p q k l hp hq op oq D C hc a w hw pd ha G r i hr hs
  let : Finite (Σ j, Cell X j) := h.1
  obtain ⟨H,R,_,hf,Nβ,hβ⟩ :=
    Coefficient.rectangleRows n z h p q k l hp hq op oq C hc a w hw pd ha G r i hr hs
  obtain ⟨Nα,hα⟩ :=
    rectangleDegree n z h p q k l hp hq op oq C hc a w hw pd ha G r i hr hs R H.ω
  obtain ⟨Nf,hf⟩ := projectedFactor hf hs
  choose α hα using hα
  choose β hβ using hβ
  obtain ⟨s,hsign⟩ := Entries.commonSign α β
  refine ⟨H,s,?_⟩
  intro u t v x
  obtain ⟨Nv,hv⟩ := Input.actualSingleLate G r i hr u v
  obtain ⟨m,hm,ha',hb',hprod⟩ := hsign (max 2 (max Nf Nv))
  obtain ⟨E,he,hu,hx⟩ := hv m (by omega)
  subst m
  refine ⟨E,hx,?_⟩
  obtain ⟨f,g,hfin,hg,tr⟩ := hf E (by omega) u t hu
  have hread := hβ E.m hb' u v E.sectionMap hu E.represents t g hg
  intro c hclass
  have hsup := supported_of_class G z h hp op C _ E.collapseMap E.supported c hclass
  have hdeg := hα E.m ha' u t f hfin (RectangleSpec.projection G i E.m u t)
    (fun Z y => projection_tag (r := r) Z y) E.collapseMap E.supported c hsup
  let d := productDegrees H.ω (show r.toNat + ((n:ℤ)-r).toNat = n by omega)
    G.model.d₁ G.model.d₂ c u t
  have hd := Entries.labelledEntry H E hs u t f g tr (by omega) C.src _
    ((α E.m ha' : ℤ) * d) hread (fun y => by rw [mul_smul]; exact hdeg y)
  refine hd.trans ?_
  rw [← hprod,Units.val_mul,mul_smul,mul_smul,smul_comm d]

/-- A single pair of units works for the entire bidegree, with equality
of cellular chains before taking boundaries. -/
theorem productRows {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X]
    (n : ℕ) (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
    (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (hp : Spherical p k) (hq : Spherical q l)
    (op : Orientation p k) (oq : Orientation q l)
    (C : Data (bundle n z h p k hp op) n) (hc : compatible C)
    (a : Collapse (bundle n z h p k hp op) n l) (w : PDSpec.cycles (X := X) ∅ n)
    (hw : PDSpec.cls w = z ∨ PDSpec.cls w = -z)
    (pd : PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w))
    (ha : Normalized C l a (PDSpec.cls w))
    (G : Geometric p q k l n a) (r i : ℤ) (hr : 0 ≤ r) (hs : r ≤ n) :
    letI : Finite (Σ j, Cell X j) := h.1
    ∃ H : Rows G hp hq op (r-i), rowFormula r i H z h C w hr hs := by
  let : Finite (Σ j, Cell X j) := h.1
  obtain ⟨H,s,hf⟩ := productEntries n z h p q k l hp hq op oq C hc a w hw pd ha G r i hr hs
  exact ⟨H,Entries.assemble r i H z h C hr hs w pd ha s hf⟩

theorem productEvaluation : EvaluationSpec.calculation.{u} :=
  productEvaluationOfEntries productEntries

end IndexGeometry.TOP08.CollapseCap
