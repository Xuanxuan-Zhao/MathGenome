import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSmashGeometry

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
open Block ThomLevels Filtration EnrichedSpec JointTopology.Homotopy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

structure Models where
  A : Seq.{0} ⥤ Seq.{0}
  p : A ⟶ 𝟭 _
  cof : ∀ Y, QuillenSpec.cofibrant (A.obj Y)
  triv : ∀ Y, (LevelSpec.fib LevelSpec.seq ⊓ LevelSpec.weak LevelSpec.seq) (p.app Y)
  T : Seq.{0} ⥤ Sp.{0}
  adj : T ⊣ restriction
  models : preservesModels T
  weak : Spans.Preserves OrderedSmash.W Spans.O (A ⋙ T)

abbrev Models.G (H : Models) := H.A ⋙ H.T
variable {B : BU} (M : Realization B) (H : Models) (D : DayModel)
structure Input (P : Base B) (r : ℕ) where
  K : Spaces.Objects.{0}
  cof : liftsTrivial K
  proj : BasedMap K.val (level P M.A r)
  fib : LevelSpec.serre proj.hom
  weak : HPi.Spec.weakEquivalence proj.hom
  valid : IsSpectrum (free (2*r) K)
  i : (⟨free (2*r) K,valid⟩ : Sp.{0}) ⟶ H.G.obj (M.obj P).E
  lift : BasedMap K.val ((H.A.obj (M.obj P).E).obj.stage (2*r))
  project : ∀ x, HEq ((H.p.app (M.obj P).E).hom.level _ (lift x)) (proj x)
  generator : ∀ x, (H.adj.unit.app (H.A.obj (M.obj P).E)).hom.level _ (lift x) =
    i.level _ (gen _ K x)

variable {P Q S U : Base B}
abbrev Input.obj {M H} {r} (a : Input M H P r) : Sp.{0} := ⟨_,a.valid⟩

def Formula {r : ℕ} {Y : Seq.{0}} (b : OrderedSmash.FreePair M P Q r Y)
    (a : Input M H P r) (c : Input M H Q r)
    (e : letI := D.tensor
         orthQ.obj (H.G.obj (M.obj P).E ⊗ H.G.obj (M.obj Q).E) ⟶ orthQ.obj (H.G.obj Y)) : Prop :=
  letI := D.tensor
  ∃ (l : BasedMap (smash a.K.val c.K.val) ((H.A.obj Y).obj.stage (2*(r+r))))
    (f : a.obj ⊗ c.obj ⟶ H.G.obj Y),
    (∀ x y, (H.p.app Y).hom.level _ (l (SpaceBridge.smashPoint _ _ x y)) =
      b.gen (OrderedSmash.pair M P Q r (a.proj x) (c.proj y))) ∧
    (∀ x y, HEq ((H.adj.unit.app (H.A.obj Y)).hom.level _ (l (SpaceBridge.smashPoint _ _ x y)))
      (f.level _ ((D.d a.obj c.obj).p (2*r) (2*r) (gen _ a.K x) (gen _ c.K y)))) ∧
    orthQ.map (a.i ⊗ₘ c.i) ≫ e = orthQ.map f

variable (E : Exhaustion B)
abbrev loc := (Spans.pointwise Spans.O).Q
def src (P Q : Base B) : Spans.Chain Sp.{0} Spans.O :=
  letI := D.tensor
  let A := fun P n => H.G.obj (M.obj (part E P ⟨n⟩)).E
  ⟨fun n => A P n ⊗ A Q n,fun n => A P n ⊗ A Q n,fun _ => 𝟙 _,
    fun n => H.G.map (M.map (grow E P (OrderedSmash.leNext n))) ⊗ₘ
      H.G.map (M.map (grow E Q (OrderedSmash.leNext n))),fun _ => Spans.oid _⟩

def srcMap (u : Over P S) (v : Over Q U) : src M H D E P Q ⟶ src M H D E S U := by
  letI := D.tensor
  let f := fun n : ℕ => H.G.map (M.map (push E u ⟨n⟩)) ⊗ₘ H.G.map (M.map (push E v ⟨n⟩))
  refine ⟨f,f,fun _ => (Category.id_comp _).trans (Category.comp_id _).symm,?_⟩
  intro n
  dsimp only [f,src]
  rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,← Functor.map_comp,
    ← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,← M.compose,← M.compose,
    ← M.compose,← M.compose]
  rfl

structure Comparison (I : ∀ P r, Input M H P r) {r : Index → ℕ} (X : OrderedSmash M E r) where
  iso : ∀ P Q, loc.obj (src M H D E P Q) ≅ loc.obj ((Spans.action H.G H.weak).obj (X.chain P Q))
  natural : ∀ {P Q S U} (u : Over P S) (v : Over Q U),
    loc.map (srcMap M H D E u v) ≫ (iso S U).hom =
      (iso P Q).hom ≫ loc.map ((Spans.action H.G H.weak).map (X.map u v))
  formula : ∀ P Q n, Formula M H D (X.node P Q n) (I _ _) (I _ _)
    ((Spans.ev Spans.O n).map (iso P Q).hom)

def result : Prop :=
  ∃ H : Models, ∀ {B : BU} (_ : BottSystem B) (M : Realization B), M.Invariance →
    ∃ I : ∀ P r, Input M H P r, ∀ (D : DayModel), (letI := D.tensor; MonoidalClosed Sp.{0}) →
      ∀ (E : Exhaustion B) (r : Index → ℕ) (X : OrderedSmash M E r),
        Nonempty (Comparison M H D E I X)

end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
