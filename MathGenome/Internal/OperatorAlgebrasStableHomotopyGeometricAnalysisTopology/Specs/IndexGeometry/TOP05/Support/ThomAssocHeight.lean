import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomAssocStages

noncomputable section
open CategoryTheory JointTopology.Homotopy Topology
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height
open BottSpaceSpec ThomFunctorSpec Filtration
set_option backward.isDefEq.respectTransparency false
variable {B : BU} (E : Exhaustion B) (P : Base B)

def space : Base B :=
  ⟨{z : P.X × ℝ // ∃ n : ℕ, (n : ℝ) ≤ z.2 ∧ P.f z.1 ∈ E.sets ⟨n⟩},
   ⟨fun x => P.f x.val.1, P.f.continuous.comp continuous_subtype_val.fst⟩⟩

def project : Over (space E P) P :=
  ⟨⟨fun x => x.val.1, continuous_subtype_val.fst⟩, fun _ => rfl⟩

def height : C((space E P).X, ℝ) := ⟨fun x => x.val.2, continuous_subtype_val.snd⟩

def cut (i : Index) : Base B :=
  ⟨{x : (space E P).X // height E P x ≤ (i.down : ℝ)},
   ⟨fun x => (space E P).f x.val, (space E P).f.continuous.comp continuous_subtype_val⟩⟩

def cuts : Tower (space E P) where
  stage := cut E P
  incl _ := ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ => rfl⟩
  step {i j} h :=
    ⟨⟨fun x => ⟨x.val, le_trans x.property (Nat.cast_le.mpr (show i.down ≤ j.down from h))⟩,
      continuous_subtype_val.subtype_mk _⟩, fun _ => rfl⟩
  triangle _ _ := rfl
  embedding i := (isClosed_le (height E P).continuous
    (continuous_const (y := (i.down : ℝ)))).isClosedEmbedding_subtypeVal
  cofinal K hk := by
    obtain ⟨b,hb⟩ := (hk.image (height E P).continuous).bddAbove
    obtain ⟨n,hn⟩ := exists_nat_ge b
    exact ⟨⟨n⟩, fun x hx => ⟨⟨x, le_trans (hb (Set.mem_image_of_mem _ hx)) hn⟩,rfl⟩⟩

def slice (i : Index) : Over (part E P i) ((cuts E P).stage i) :=
  ⟨⟨fun x => ⟨⟨(x.val,i.down),i.down,le_rfl,x.property⟩,le_rfl⟩,
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _⟩,fun _ => rfl⟩

def down (i : Index) : Over ((cuts E P).stage i) (part E P i) :=
  by
    have mem (x : (cut E P i).X) : P.f x.val.val.1 ∈ E.sets i := by
      obtain ⟨n,hn,h⟩ := x.val.property
      have hi : n ≤ i.down := Nat.cast_le.mp (hn.trans x.property)
      exact E.mono (show (⟨n⟩ : Index) ≤ i from hi) h
    exact ⟨⟨fun x => ⟨x.val.val.1, mem x⟩,
      (continuous_subtype_val.comp continuous_subtype_val).fst.subtype_mk _⟩,fun _ => rfl⟩

def project_weakSpec : Prop :=
  ∀ {B : BU} (E : Exhaustion B) (P : Base B), HPi.Spec.weakEquivalence (project E P).g
def down_sliceSpec : Prop :=
  ∀ {B : BU} (E : Exhaustion B) (P : Base B) (i : Index),
  (slice E P i).thenMap (down E P i) = Over.id _
def slice_downSpec : Prop :=
  ∀ {B : BU} (E : Exhaustion B) (P : Base B) (i : Index),
  ∃ H : ContinuousMap.Homotopy ((down E P i).thenMap (slice E P i)).g (ContinuousMap.id _),
    ∀ (t : I) x, ((cuts E P).stage i).f (H (t,x)) = ((cuts E P).stage i).f x
def down_stepSpec : Prop :=
  ∀ {B : BU} (E : Exhaustion B) (P : Base B) {i j : Index} (h : i ≤ j),
  ((cuts E P).step h).thenMap (down E P j) = (down E P i).thenMap (grow E P h)
def down_isoSpec : Prop :=
  ∀ {B : BU} (E : Exhaustion B) (P : Base B) (i : Index) (M : Realization B),
  M.Invariance → IsIso (M.arrow (down E P i))
def project_isoSpec : Prop :=
  ∀ {B : BU} (E : Exhaustion B) (P : Base B) (M : Realization B),
  M.Invariance → IsIso (M.arrow (project E P))

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height
