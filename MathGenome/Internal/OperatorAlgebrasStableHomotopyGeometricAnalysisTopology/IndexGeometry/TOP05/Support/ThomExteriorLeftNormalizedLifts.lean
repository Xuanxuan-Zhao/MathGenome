import Mathlib.CategoryTheory.Limits.Comma
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftNormalizedLifts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorLeftJointLifts

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison.Transfer
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy
open OrthogonalComparison OrthogonalSpec ConvolutionSpec
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableExcision.Specs StableConesSpec
open UnitDescent FilteredTrace
open TelescopeSpec (next)
variable [p : Preadditive H]
local notation "I₀" => Filtration.Index
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
local instance : HasColimitsOfSize.{0,0} Sp.{0} := LevelModel.orthColimits

variable (i : I₀)

def legStep (A : Augmented) : legOf i A ⟶ legOf (next i) A :=
  CategoryTheory.Arrow.homMk' (restriction.map (A.diagram.map (TelescopeSpec.step i))) (𝟙 _)
    (by rw [Category.comp_id,← restriction.map_comp,A.cone.w])

omit p in
theorem aug_step (A : Augmented) :
    advance (c A.diagram) i ≫ (augIso (next i) A).hom =
      (augIso i A).hom ≫ cofib.map (legStep i A) := by
  let f : CategoryTheory.Arrow.mk ((c A.diagram).ι.app i) ⟶
      CategoryTheory.Arrow.mk ((c A.diagram).ι.app (next i)) :=
    CategoryTheory.Arrow.homMk' (restriction.map ((replace.obj A.diagram).map
      (TelescopeSpec.step i))) (𝟙 _) (by
        rw [Category.comp_id]
        exact (c A.diagram).w (TelescopeSpec.step i))
  change cofib.map f ≫ cofib.map (augSquare (next i) A) =
    cofib.map (augSquare i A) ≫ cofib.map (legStep i A)
  rw [← cofib.map_comp,← cofib.map_comp]
  apply congrArg cofib.map
  apply CategoryTheory.Arrow.hom_ext
  · change restriction.map ((replace.obj A.diagram).map (TelescopeSpec.step i)) ≫
        restriction.map ((project A.diagram).app (next i)) =
      restriction.map ((project A.diagram).app i) ≫
        restriction.map (A.diagram.map (TelescopeSpec.step i))
    rw [← restriction.map_comp,← restriction.map_comp,(project A.diagram).naturality]
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem transport_step {A B : Augmented} (f : W.Q.obj A.diagram ⟶ W.Q.obj B.diagram) :
    cofib.map (legStep i A) ≫ transport (next i) (A := A) (B' := B) f =
      transport i (A := A) (B' := B) f ≫ cofib.map (legStep i B) := by
  apply (cancel_epi (augIso i A).hom).mp
  unfold transport
  rw [← Category.assoc,← aug_step,Category.assoc,Iso.hom_inv_id_assoc,
    ← Category.assoc,← transition,Category.assoc,aug_step,Category.assoc,
    Iso.hom_inv_id_assoc,Category.assoc]

variable {B : BU} (P : Base B)
section
variable {F : BottSystem B} {M : Realization B} (C : Construction F M)
    (hi : Covered C.exhaustion (point B) i) (hj : Covered C.exhaustion (point B) (next i))

theorem node_step :
    (unary P C).diagram.map (TelescopeSpec.step i) ≫ nodeEnter P (next i) C hj =
      nodeEnter P i C hi ≫ (input C P).diagram.map (TelescopeSpec.step i) := by
  have := point_iso P i C hi
  have := point_iso P (next i) C hj
  apply (cancel_mono ((left.includePoint C P).app (next i))).mp
  rw [nodeEnter,nodeEnter,Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id,
    Category.assoc,(left.includePoint C P).naturality,Category.assoc,IsIso.inv_hom_id_assoc]
  exact (left.insertDiagram C P).naturality (TelescopeSpec.step i)

theorem enter_step :
    legStep i (unary P C) ≫ enterArrow P (next i) C hj =
      enterArrow P i C hi ≫ legStep i (input C P) := by
  apply CategoryTheory.Arrow.hom_ext
  · change restriction.map ((unary P C).diagram.map (TelescopeSpec.step i)) ≫
        restriction.map (nodeEnter P (next i) C hj) =
      restriction.map (nodeEnter P i C hi) ≫
        restriction.map ((input C P).diagram.map (TelescopeSpec.step i))
    rw [← restriction.map_comp,← restriction.map_comp,node_step]
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
end

variable (M : Realization B) (F : BottSystem B) (w : M.Invariance)
local notation "C₀" => construction F M w
variable (hi : Covered (construction F M w).exhaustion (point B) i)
  (hj : Covered (construction F M w).exhaustion (point B) (next i))

theorem paired_step (b : Bool) :
    cofib.map (legStep i (unary P C₀)) ≫ paired M F w P (next i) hj b =
      paired M F w P i hi b ≫ cofib.map (legStep i (unary P C₀)) := by
  unfold paired
  rw [← Category.assoc,← cofib.map_comp,enter_step,cofib.map_comp,Category.assoc,Category.assoc]
  exact congrArg (cofib.map (enterArrow P i C₀ hi) ≫ ·)
    (transport_step i (A := input C₀ P) (B := unary P C₀) (comparison M F w P b))

def originalStep (E : Exhaustion B) :
    original M i E P ⟶ original M (next i) E P :=
  CategoryTheory.Arrow.homMk' (M.map (grow E P (leOfHom (TelescopeSpec.step i)))) (𝟙 _)
    (by rw [Category.comp_id,← M.compose]; rfl)

theorem cofiber_step :
    cofib.map (legStep i (unary P C₀)) ≫ (cofiberIso M F w P (next i)).hom =
      (cofiberIso M F w P i).hom ≫ advance (Support.partCone M (C₀).exhaustion P) i := by
  let f := originalStep i P M (C₀).exhaustion
  have e : legStep i (unary P C₀) = derive.mapArrow.map f := by
    apply CategoryTheory.Arrow.hom_ext
    · rfl
    · exact (derive.map_id _).symm
  rw [e]
  exact fromDerived_nat f

theorem action_step (b : Bool) :
    advance (Support.partCone M (C₀).exhaustion P) i ≫ action M F w P (next i) hj b =
      action M F w P i hi b ≫ advance (Support.partCone M (C₀).exhaustion P) i := by
  apply (cancel_epi (cofiberIso M F w P i).hom).mp
  unfold action
  rw [← Category.assoc,← cofiber_step,Category.assoc,Iso.hom_inv_id_assoc,
    ← Category.assoc,paired_step i P M F w hi hj,Category.assoc,cofiber_step,
    Category.assoc,Iso.hom_inv_id_assoc,Category.assoc]


theorem relativeDefect_step :
    advance (Support.partCone M (C₀).exhaustion P) i ≫ relativeDefect M F w P (next i) hj =
      relativeDefect M F w P i hi ≫ advance (Support.partCone M (C₀).exhaustion P) i := by
  rw [relativeDefect,relativeDefect,Preadditive.comp_sub,Preadditive.sub_comp,
    action_step i P M F w hi hj,action_step i P M F w hi hj]

/-- Choose one family computing the relative comparison at all covered indices. -/
def Computes (z : JointFamily M F w) : Prop :=
  ∀ i hi P, z.d i hi P ≫ projectTo M F w i P = relativeDefect M F w P i hi

theorem has_computing_family : ∃ z : JointFamily M F w, Computes M F w z := by
  choose d hd kd using fun j h P => exact_lift M F w P j h
  have nat (j) (h) {U V : Base B} (u : ThomFunctorSpec.Over U V) :
      d j h U ≫ projectTo M F w j U ≫ quotientMap M F w j u =
        quotientMap M F w j u ≫ d j h V ≫ projectTo M F w j V := by
    rw [← Category.assoc,kd,kd]
    exact (relativeDefect_natural M F w j h u).symm
  exact ⟨⟨d,hd,nat⟩,kd⟩

variable {M F w} {z : JointFamily M F w} (hz : Computes M F w z)
include hz

theorem vertical :
    let k := z.d i hi P - advance (Support.partCone M (C₀).exhaustion P) i ≫ z.d (next i) hj P
    (∃ s, bd (Support.partCone M (C₀).exhaustion P) i ≫ s = k) ∧
    (∃ t, t ≫ M.arrow (Filtration.inc (C₀).exhaustion P (next i)) = k) := by
  let a := Support.partCone M (C₀).exhaustion P
  have e := (advance_spec a i).1
  dsimp only
  constructor
  · apply (((Triangles.exactness p (a.ι.app i)).2.1 _).1 _).mp
    change RelativeTower.inc a i ≫ _ = 0
    rw [Preadditive.comp_sub,← Category.assoc,e,z.lift,z.lift,sub_self]
  · apply (((Triangles.exactness p (a.ι.app (next i))).1 _).2 _).mp
    change _ ≫ RelativeTower.inc a (next i) = 0
    have d (j) (h) : z.d j h P ≫ RelativeTower.inc a j = relativeDefect M F w P j h :=
      hz j h P
    rw [Preadditive.sub_comp,Category.assoc,d,← e,← Category.assoc,d,
      relativeDefect_step i P M F w hi hj,sub_self]

omit hz in
private theorem vanish_tail {A : I₀ → H} (r : ∀ j, A j ⟶ A (next j)) {T : H}
    (full : ∀ u : ∀ j, A j ⟶ T, (∀ j, r j ≫ u (next j) = u j) → ∀ j, u j = 0)
    (N : ℕ) (u : ∀ j : I₀, N ≤ j.down → (A j ⟶ T))
    (hu : ∀ (j : I₀) (h : N ≤ j.down), r j ≫ u (next j) (Nat.le.step h) = u j h) :
    ∀ j h, u j h = 0 := by
  induction N with
  | zero => exact fun j _ => full (fun k => u k (Nat.zero_le _)) (fun k => hu k _) j
  | succ N ih =>
    let v : ∀ j : I₀, N ≤ j.down → (A j ⟶ T) :=
      fun j h => r j ≫ u (next j) (Nat.succ_le_succ h)
    have hv : ∀ (j : I₀) (h : N ≤ j.down), r j ≫ v (next j) (Nat.le.step h) = v j h := by
      intro j h
      unfold v
      rw [hu (next j) (Nat.succ_le_succ h)]
    intro j h
    exact (hu j h).symm.trans (ih v hv j (Nat.le_of_succ_le h))

/-- A computing lift is annihilated by every map vanishing on the parts,
even before precomposition with the projection from the total spectrum. -/
theorem lift_annihilates {T : H} (y : M.T P ⟶ T)
    (hy : ∀ j, M.arrow (Filtration.inc (C₀).exhaustion P j) ≫ y = 0) :
    z.d i hi P ≫ y = 0 := by
  let a := Support.partCone M (C₀).exhaustion P
  have cov (j : I₀) (e : i.down ≤ j.down) : Covered (C₀).exhaustion (point B) j :=
    fun x => (construction F M w).exhaustion.mono (show i ≤ j from e) (hi x)
  let u : ∀ j : I₀, i.down ≤ j.down → (rel a j ⟶ T) := fun j e => z.d j (cov j e) P ≫ y
  have hu (j : I₀) (e : i.down ≤ j.down) : advance a j ≫ u (next j) (Nat.le.step e) = u j e := by
    obtain ⟨t,ht⟩ := (vertical j P (cov j e) (cov (next j) (Nat.le.step e)) hz).2
    have eq := congrArg (fun k => k ≫ y) ht
    rw [Category.assoc,hy,comp_zero,Preadditive.sub_comp,Category.assoc,eq_comm,sub_eq_zero] at eq
    exact eq.symm
  exact vanish_tail (advance a)
    (relative_vanish a ((tower (C₀).exhaustion P).telescope M) (suspended M (tower (C₀).exhaustion P))
      (advance a) (advance_spec a)) i.down u hu i le_rfl

theorem lift_factor {R : ConvenientSpectrum.{0}} (u : R ⟶ (M.obj P).E)
    (h : ∀ j, ∃ a : M.T (part (C₀).exhaustion P j) ⟶ L.obj R,
      a ≫ L.map u = M.arrow (Filtration.inc (C₀).exhaustion P j)) :
    ∃ t : quotient M F w i P ⟶ L.obj R, t ≫ L.map u = z.d i hi P := by
  apply (((Triangles.exactness p u).1 _).2 _).mp
  apply lift_annihilates i P hi hz
  intro j
  exact (((Triangles.exactness p u).1 _).2 _).mpr (h j)

theorem lift_fold (E : Exhaustion B) :
    ∃ t : quotient M F w i P ⟶ M.T (family E P),
      t ≫ M.arrow (fold E P) = z.d i hi P := by
  apply lift_factor i P hi hz (M.map (fold E P))
  intro j
  obtain ⟨k,hk⟩ := E.captures _ ((C₀).exhaustion.compact j)
  let a : ThomFunctorSpec.Over (part (C₀).exhaustion P j) (family E P) :=
    ⟨⟨fun x => ⟨k,⟨x.val,hk x.property⟩⟩,
      continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)⟩,fun _ => rfl⟩
  exact ⟨M.arrow a,by rw [Realization.arrow,← L.map_comp,← M.compose]; rfl⟩

theorem lift_defect : z.d i hi P ≫ defect M F w P = 0 := by
  obtain ⟨t,ht⟩ := lift_fold i P hi hz (C₀).exhaustion
  rw [← ht,Category.assoc,(fold_factor M F w P (C₀).exhaustion).2,comp_zero]


end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison.Transfer
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison.Transfer
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy
open OrthogonalComparison OrthogonalSpec ConvolutionSpec
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableExcision.Specs StableConesSpec
namespace Joint.Normalized
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "Sq" => CategoryTheory.Arrow
local notation "S₁" => (suspensionFunctor ⋙ L)
open CategoryTheory.Arrow (homMk')
set_option backward.defeqAttrib.useBackward true
variable {A T U : Sq Spec₀} [p : Preadditive H]

theorem collapse {Z : H} (d : cofib.obj A ⟶ Z) (h : into A ≫ d = 0)
    (e : A ⟶ A) (he : e.left = 𝟙 _) : cofib.map e ≫ d = d := by
  obtain ⟨s,hs⟩ := (((Triangles.exactness p A.hom).2.1 _).1 d).mp h
  change exitMap A ≫ s = d at hs
  rw [← hs,← Category.assoc,map_exit,he,CategoryTheory.Functor.map_id]
  erw [Category.comp_id]

section
variable [HasBinaryProducts Spec₀]

abbrev double (T : Sq Spec₀) := CategoryTheory.Arrow.mk (prod.lift T.hom T.hom)
def first (T : Sq Spec₀) : double T ⟶ T := homMk' (𝟙 _) prod.fst (by simp)
def second (T : Sq Spec₀) : double T ⟶ T := homMk' (𝟙 _) prod.snd (by simp)
def diag (T : Sq Spec₀) : T ⟶ double T :=
  homMk' (𝟙 _) (prod.lift (𝟙 _) (𝟙 _)) (by ext <;> simp)

theorem diag_first (T : Sq Spec₀) : diag T ≫ first T = 𝟙 _ := by
  apply CategoryTheory.Arrow.hom_ext <;> simp [diag,first]
theorem diag_second (T : Sq Spec₀) : diag T ≫ second T = 𝟙 _ := by
  apply CategoryTheory.Arrow.hom_ext <;> simp [diag,second]

theorem unique {Z : H} {x y : cofib.obj (double T) ⟶ Z}
    (hi : into (double T) ≫ x = into (double T) ≫ y)
    (hd : cofib.map (diag T) ≫ x = cofib.map (diag T) ≫ y) : x = y := by
  have e := collapse (x-y) (by rw [Preadditive.comp_sub,hi,sub_self])
    (first T ≫ diag T) (Category.id_comp _)
  rw [cofib.map_comp,Category.assoc,Preadditive.comp_sub,hd,sub_self,comp_zero] at e
  exact sub_eq_zero.mp e.symm

theorem exists_normal (T : Sq Spec₀) :
    ∃ z : cofib.obj (double T) ⟶ L.obj T.right,
      into (double T) ≫ z = L.map (first T).right - L.map (second T).right ∧
      z ≫ into T = cofib.map (first T) - cofib.map (second T) ∧
      cofib.map (diag T) ≫ z = 0 := by
  obtain ⟨z,hz,kz⟩ := section_lift (first T) (second T) (diag T) rfl
    (diag_first T) (diag_second T) (Category.id_comp _)
  have h : L.map (diag T).right ≫ into (double T) ≫ z = 0 := by
    rw [hz,Preadditive.comp_sub,← L.map_comp,← L.map_comp]
    change L.map (diag T ≫ first T).right - L.map (diag T ≫ second T).right = _
    rw [diag_first,diag_second,sub_self]
  refine ⟨z - cofib.map (first T) ≫ cofib.map (diag T) ≫ z,?_,?_,?_⟩
  · rw [Preadditive.comp_sub,← Category.assoc,into_map,Category.assoc,
      ← Category.assoc (into T),into_map,Category.assoc,h,comp_zero,sub_zero,hz]
  · rw [Preadditive.sub_comp,Category.assoc,Category.assoc,kz,Preadditive.comp_sub,
      ← cofib.map_comp,← cofib.map_comp,diag_first,diag_second,sub_self,comp_zero,sub_zero]
  · rw [Preadditive.comp_sub,← Category.assoc,← cofib.map_comp,diag_first,
      cofib.map_id,Category.id_comp,sub_self]

def theta (T : Sq Spec₀) := (exists_normal T).choose

theorem natural (u : double A ⟶ double T) (f : A ⟶ T)
    (h₁ : u ≫ first T = first A ≫ f) (h₂ : u ≫ second T = second A ≫ f)
    (hd : diag A ≫ u = f ≫ diag T) :
    cofib.map u ≫ theta T = theta A ≫ L.map f.right := by
  unfold theta
  apply unique
  · rw [← Category.assoc,into_map,Category.assoc,(exists_normal T).choose_spec.1,
      ← Category.assoc,(exists_normal A).choose_spec.1,Preadditive.comp_sub,Preadditive.sub_comp,
      ← L.map_comp,← L.map_comp,← L.map_comp,← L.map_comp]
    change L.map (u ≫ first T).right - L.map (u ≫ second T).right = _
    rw [h₁,h₂]; rfl
  · rw [← Category.assoc,← cofib.map_comp,hd,cofib.map_comp,Category.assoc,
      (exists_normal T).choose_spec.2.2,comp_zero,← Category.assoc,
      (exists_normal A).choose_spec.2.2,zero_comp]
end

/-- A homotopy comparison can be tested on another arrow with the same
source. The endomorphism e removes the ambiguity of extending a boundary. -/
theorem simultaneous {X Y Z : Spec₀} {D D' : H} {a : X ⟶ Y} {b : X ⟶ Z}
    (u : CategoryTheory.Arrow.mk a ⟶ CategoryTheory.Arrow.mk b)
    (hu : u.left = 𝟙 X)
    (e : CategoryTheory.Arrow.mk b ⟶ CategoryTheory.Arrow.mk b)
    (he : (S₁).map e.left ≫ (S₁).map a = (S₁).map a)
    (r : D ⟶ D')
    (k : cofib.obj (CategoryTheory.Arrow.mk b) ⟶ D')
    (l : cofib.obj (CategoryTheory.Arrow.mk a) ⟶ D)
    (hk : into _ ≫ k = 0) (hl : into _ ≫ l = 0)
    (hk' : cofib.map e ≫ k = 0) (h : cofib.map u ≫ k = l ≫ r) :
    ∃ s : (S₁).obj X ⟶ D, k = exitMap (CategoryTheory.Arrow.mk b) ≫ s ≫ r := by
  let A := CategoryTheory.Arrow.mk a
  let B := CategoryTheory.Arrow.mk b
  obtain ⟨t,ht⟩ := (((Triangles.exactness p b).2.1 _).1 k).mp hk
  obtain ⟨s,hs⟩ := (((Triangles.exactness p a).2.1 _).1 l).mp hl
  change exitMap B ≫ t = k at ht
  change exitMap A ≫ s = l at hs
  have h0 : exitMap A ≫ (t - s ≫ r) = 0 := by
    rw [Preadditive.comp_sub,← Category.assoc,hs,← h,← ht,← Category.assoc,map_exit,hu]
    erw [(S₁).map_id X,Category.comp_id,sub_self]
  obtain ⟨v,hv⟩ := (((Triangles.exactness p a).2.2 _).1 _).mp h0
  change (S₁).map a ≫ v = t - s ≫ r at hv
  have h1 : (S₁).map e.left ≫ (t - s ≫ r) = t - s ≫ r := by
    rw [← hv,← Category.assoc,he]
  have h2 : exitMap B ≫ (S₁).map e.left ≫ t = 0 := by
    rw [← Category.assoc,← map_exit,Category.assoc,ht,hk']
  refine ⟨(show (S₁).obj X ⟶ D from s) - (S₁).map (show X ⟶ X from e.left) ≫ s,?_⟩
  have h3 := congrArg (fun q => exitMap B ≫ q) h1
  rw [Preadditive.comp_sub,Preadditive.comp_sub,Preadditive.comp_sub,h2,ht] at h3
  rw [Preadditive.sub_comp,Category.assoc,Preadditive.comp_sub]
  exact by change k = exitMap B ≫ s ≫ r - exitMap B ≫ (S₁).map e.left ≫ s ≫ r
           rw [← sub_add_cancel k (exitMap B ≫ s ≫ r),← h3]; abel

variable [HasBinaryProducts Spec₀]

def pair (a b : A ⟶ T) (h : a.left = b.left) : A ⟶ double T :=
  homMk' a.left (prod.lift a.right b.right)
    (by apply prod.hom_ext
        · simp only [Category.assoc,prod.lift_fst]; exact a.w
        · simp only [Category.assoc,prod.lift_snd]; rw [h]; exact b.w)

theorem pair_first (a b : A ⟶ T) (h : a.left = b.left) :
    pair a b h ≫ first T = a := by
  apply CategoryTheory.Arrow.hom_ext
  · exact Category.comp_id _
  · exact prod.lift_fst _ _

theorem pair_second (a b : A ⟶ T) (h : a.left = b.left) :
    pair a b h ≫ second T = b := by
  apply CategoryTheory.Arrow.hom_ext
  · exact (Category.comp_id _).trans h
  · exact prod.lift_snd _ _

theorem double_ext {f g : A ⟶ double T} (h : f ≫ first T = g ≫ first T)
    (k : f ≫ second T = g ≫ second T) : f = g := by
  apply CategoryTheory.Arrow.hom_ext
  · have e : f.left ≫ 𝟙 _ = g.left ≫ 𝟙 _ := congrArg (fun q => q.left) h
    simpa using e
  · apply prod.hom_ext
    · exact congrArg (fun q => q.right) h
    · exact congrArg (fun q => q.right) k

def value (a b : A ⟶ T) (h : a.left = b.left) :=
  cofib.map (pair a b h) ≫ theta T

theorem into_value (a b : A ⟶ T) (h : a.left = b.left) :
    into A ≫ value a b h = L.map a.right - L.map b.right := by
  unfold value theta
  rw [← Category.assoc,into_map,Category.assoc,(exists_normal T).choose_spec.1,
    Preadditive.comp_sub,← L.map_comp,← L.map_comp]
  change L.map (pair a b h ≫ first T).right - L.map (pair a b h ≫ second T).right = _
  rw [pair_first,pair_second]

theorem value_into (a b : A ⟶ T) (h : a.left = b.left) :
    value a b h ≫ into T = cofib.map a - cofib.map b := by
  unfold value theta
  rw [Category.assoc,(exists_normal T).choose_spec.2.1,Preadditive.comp_sub,
    ← cofib.map_comp,← cofib.map_comp,pair_first,pair_second]

theorem value_pre (a b : A ⟶ T) (h : a.left = b.left) (f : U ⟶ A) :
    cofib.map f ≫ value a b h = value (f ≫ a) (f ≫ b) (by
      change f.left ≫ a.left = f.left ≫ b.left
      rw [h]) := by
  unfold value
  rw [← Category.assoc,← cofib.map_comp]
  congr 2
  apply double_ext <;> rw [Category.assoc] <;> simp only [pair_first,pair_second]

theorem value_post (a b : A ⟶ T) (h : a.left = b.left) (f : T ⟶ U) :
    value a b h ≫ L.map f.right = value (a ≫ f) (b ≫ f) (by
      change a.left ≫ f.left = b.left ≫ f.left
      rw [h]) := by
  let u := pair (first T ≫ f) (second T ≫ f) rfl
  have hf : u ≫ first U = first T ≫ f := pair_first _ _ _
  have hs : u ≫ second U = second T ≫ f := pair_second _ _ _
  have hd : diag T ≫ u = f ≫ diag U := by
    apply double_ext
    · rw [Category.assoc,hf,← Category.assoc,diag_first,Category.id_comp,Category.assoc,diag_first,Category.comp_id]
    · rw [Category.assoc,hs,← Category.assoc,diag_second,Category.id_comp,Category.assoc,diag_second,Category.comp_id]
  unfold value
  rw [Category.assoc,← natural u f hf hs hd,← Category.assoc,← cofib.map_comp]
  congr 2
  apply double_ext
  · rw [Category.assoc,hf,← Category.assoc,pair_first,pair_first]
  · rw [Category.assoc,hs,← Category.assoc,pair_second,pair_second]

theorem value_congr {a b c d : A ⟶ T} (h : a.left = b.left) (h' : c.left = d.left)
    (ha : a = c) (hb : b = d) : value a b h = value c d h' := by
  subst c d
  rfl

theorem value_comparison {X Y Z : Spec₀} {a : X ⟶ Y} {b : X ⟶ Z}
    (u : CategoryTheory.Arrow.mk a ⟶ CategoryTheory.Arrow.mk b)
    (hu : u.left = 𝟙 X)
    (e : CategoryTheory.Arrow.mk b ⟶ CategoryTheory.Arrow.mk b)
    (he : (S₁).map e.left ≫ (S₁).map a = (S₁).map a)
    (j : U ⟶ T)
    (f g f' g' : CategoryTheory.Arrow.mk b ⟶ T)
    (h : f.left = g.left) (h' : f'.left = g'.left)
    (ef : e ≫ f = e ≫ f') (eg : e ≫ g = e ≫ g')
    (kf : L.map f.right = L.map f'.right) (kg : L.map g.right = L.map g'.right)
    (r s r' s' : CategoryTheory.Arrow.mk a ⟶ U)
    (i : r.left = s.left) (i' : r'.left = s'.left)
    (kr : L.map r.right = L.map r'.right) (ks : L.map s.right = L.map s'.right)
    (fr : u ≫ f = r ≫ j) (gs : u ≫ g = s ≫ j)
    (fr' : u ≫ f' = r' ≫ j) (gs' : u ≫ g' = s' ≫ j) :
    ∃ t : (S₁).obj X ⟶ L.obj U.right,
      value f g h - value f' g' h' = exitMap (CategoryTheory.Arrow.mk b) ≫ t ≫ L.map j.right := by
  apply simultaneous u hu e he (L.map j.right) _ (value r s i - value r' s' i')
  · rw [Preadditive.comp_sub,into_value,into_value,kf,kg,sub_self]
  · rw [Preadditive.comp_sub,into_value,into_value,kr,ks,sub_self]
  · rw [Preadditive.comp_sub,value_pre,value_pre]
    exact sub_eq_zero.mpr (value_congr _ _ ef eg)
  · rw [Preadditive.comp_sub,Preadditive.sub_comp,value_pre,value_pre,value_post,value_post]
    exact congrArg₂ (· - ·) (value_congr _ _ fr gs) (value_congr _ _ fr' gs')

theorem suspend_fixed {X Y Z : Spec₀} (d : X ⟶ X) (a : X ⟶ Y) (v : Y ⟶ Z)
    [Mono (L.map v)] (h : d ≫ a ≫ v = a ≫ v) :
    (S₁).map d ≫ (S₁).map a = (S₁).map a := by
  have e : L.map (d ≫ a) = L.map a := by
    apply (cancel_mono (L.map v)).mp
    rw [← L.map_comp,← L.map_comp,Category.assoc,h]
  obtain ⟨S,⟨α⟩,_⟩ := Triangles.suspensionEquivalence.{0}
  rw [← CategoryTheory.Functor.map_comp]
  apply (cancel_mono (α.hom.app Y)).mp
  rw [α.hom.naturality,α.hom.naturality,CategoryTheory.Functor.comp_map,
    CategoryTheory.Functor.comp_map,e]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
theorem parallel_paths {P : Sq Spec₀} (u v : P ⟶ T) (c : T ⟶ P)
    (cu : c ≫ u = 𝟙 _) (cv : c ≫ v = 𝟙 _)
    [Mono (L.map (prod.map u.left u.left))]
    (el : L.map u.left = L.map v.left) (er : L.map u.right = L.map v.right)
    {X : Spec₀} (x y : X ⟶ P.left) (l : T.left ⟶ X)
    (hx : l ≫ x = c.left) (hy : l ≫ y = c.left)
    (eu : x ≫ u.left = y ≫ u.left) (ev : x ≫ v.left = y ≫ v.left) :
    let b := prod.lift (x ≫ P.hom) (y ≫ P.hom)
    let f : CategoryTheory.Arrow.mk b ⟶ P := homMk' x prod.fst (prod.lift_fst _ _).symm
    let g : CategoryTheory.Arrow.mk b ⟶ P := homMk' y prod.snd (prod.lift_snd _ _).symm
    ∃ t : (S₁).obj X ⟶ L.obj T.left,
      value (f ≫ u) (g ≫ u) eu - value (f ≫ v) (g ≫ v) ev =
        exitMap (CategoryTheory.Arrow.mk b) ≫ t ≫ L.map T.hom := by
  intro b f g
  let a := prod.lift x y
  let I := CategoryTheory.Arrow.mk (𝟙 P.left)
  let J := CategoryTheory.Arrow.mk (𝟙 T.left)
  let j : J ⟶ T := homMk' (𝟙 _) T.hom rfl
  let r : CategoryTheory.Arrow.mk a ⟶ I := homMk' x prod.fst (by simp [a])
  let s : CategoryTheory.Arrow.mk a ⟶ I := homMk' y prod.snd (by simp [a])
  let i : I ⟶ J := homMk' u.left u.left (by simp)
  let i' : I ⟶ J := homMk' v.left v.left (by simp)
  let m : CategoryTheory.Arrow.mk a ⟶ CategoryTheory.Arrow.mk b :=
    homMk' (𝟙 _) (prod.map P.hom P.hom) (by ext <;> simp [a,b])
  let d : double T ⟶ CategoryTheory.Arrow.mk b :=
    homMk' l (prod.map c.right c.right) (by
      apply prod.hom_ext <;> simp [b,reassoc_of% hx,reassoc_of% hy])
  have df : d ≫ f = first T ≫ c := by
    apply CategoryTheory.Arrow.hom_ext
    · exact hx.trans (Category.id_comp _).symm
    · exact prod.map_fst _ _
  have dg : d ≫ g = second T ≫ c := by
    apply CategoryTheory.Arrow.hom_ext
    · exact hy.trans (Category.id_comp _).symm
    · exact prod.map_snd _ _
  let e := pair (f ≫ u) (g ≫ u) eu ≫ d
  have cl : c.left ≫ u.left = 𝟙 _ := congrArg (fun q => q.left) cu
  have he : (S₁).map e.left ≫ (S₁).map a = (S₁).map a := by
    apply suspend_fixed _ _ (prod.map u.left u.left)
    change ((x ≫ u.left) ≫ l) ≫ a ≫ _ = _
    apply prod.hom_ext <;> simp [a,reassoc_of% hx,cl,← eu]
  refine value_comparison m rfl e he j _ _ _ _ eu ev ?_ ?_ ?_ ?_
    (r ≫ i) (s ≫ i) (r ≫ i') (s ≫ i') eu ev ?_ ?_ ?_ ?_ ?_ ?_
  · unfold e
    rw [Category.assoc,Category.assoc,← Category.assoc d,df,Category.assoc,cu,
      ← Category.assoc d,df,Category.assoc,cv]
  · unfold e
    rw [Category.assoc,Category.assoc,← Category.assoc d,dg,Category.assoc,cu,
      ← Category.assoc d,dg,Category.assoc,cv]
  · change L.map (f.right ≫ u.right) = L.map (f.right ≫ v.right)
    rw [L.map_comp,L.map_comp,er]
  · change L.map (g.right ≫ u.right) = L.map (g.right ≫ v.right)
    rw [L.map_comp,L.map_comp,er]
  · change L.map (r.right ≫ u.left) = L.map (r.right ≫ v.left)
    rw [L.map_comp,L.map_comp,el]
  · change L.map (s.right ≫ u.left) = L.map (s.right ≫ v.left)
    rw [L.map_comp,L.map_comp,el]
  all_goals
    apply CategoryTheory.Arrow.hom_ext <;>
      simp [m,f,g,r,s,i,i',j,I,J]

theorem homotopy [HasPullbacks Spec₀] {P : Sq Spec₀} (u v : P ⟶ T) (c : T ⟶ P)
    (cu : c ≫ u = 𝟙 _) (cv : c ≫ v = 𝟙 _)
    [Mono (L.map (prod.map u.left u.left))]
    (el : L.map u.left = L.map v.left) (er : L.map u.right = L.map v.right)
    (a b : A ⟶ P) (h : (a ≫ u).left = (b ≫ u).left)
    (h' : (a ≫ v).left = (b ≫ v).left) :
    ∃ t : (S₁).obj A.left ⟶ L.obj T.left,
      value (a ≫ u) (b ≫ u) h - value (a ≫ v) (b ≫ v) h' =
        exitMap A ≫ t ≫ L.map T.hom := by
  let q := prod.lift u.left v.left
  let x := pullback.fst q q
  let y := pullback.snd q q
  let l := pullback.lift c.left c.left (f := q) (g := q) rfl
  have eq : x ≫ q = y ≫ q := pullback.condition
  have eu : x ≫ u.left = y ≫ u.left := by
    simpa only [q,Category.assoc,prod.lift_fst] using eq =≫ prod.fst
  have ev : x ≫ v.left = y ≫ v.left := by
    simpa only [q,Category.assoc,prod.lift_snd] using eq =≫ prod.snd
  obtain ⟨t,ht⟩ := parallel_paths u v c cu cv el er x y l
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) eu ev
  have ab : a.left ≫ q = b.left ≫ q := by
    apply prod.hom_ext
    · simp only [q,Category.assoc,prod.lift_fst]; exact h
    · simp only [q,Category.assoc,prod.lift_snd]; exact h'
  let w := prod.lift (x ≫ P.hom) (y ≫ P.hom)
  let f : CategoryTheory.Arrow.mk w ⟶ P := homMk' x prod.fst (prod.lift_fst _ _).symm
  let g : CategoryTheory.Arrow.mk w ⟶ P := homMk' y prod.snd (prod.lift_snd _ _).symm
  let m : A ⟶ CategoryTheory.Arrow.mk w :=
    homMk' (pullback.lift _ _ ab) (prod.lift a.right b.right) (by
      apply prod.hom_ext <;> simp [w,x,y])
  have mf : m ≫ f = a := CategoryTheory.Arrow.hom_ext _ _
    (pullback.lift_fst _ _ _) (prod.lift_fst _ _)
  have mg : m ≫ g = b := CategoryTheory.Arrow.hom_ext _ _
    (pullback.lift_snd _ _ _) (prod.lift_snd _ _)
  refine ⟨(S₁).map m.left ≫ t,?_⟩
  rw [Category.assoc,← Category.assoc,← map_exit,Category.assoc,← ht,
    Preadditive.comp_sub,value_pre,value_pre]
  exact congrArg₂ (· - ·) (value_congr _ _ (by rw [← Category.assoc,mf])
    (by rw [← Category.assoc,mg])) (value_congr _ _ (by rw [← Category.assoc,mf])
    (by rw [← Category.assoc,mg]))


open HomotopicalAlgebra

theorem path_difference [ModelCategory Spec₀] [L.IsLocalization (weakEquivalences Spec₀)]
    {P : Sq Spec₀} (u v : P ⟶ T) (c : T ⟶ P)
    (cu : c ≫ u = 𝟙 _) (cv : c ≫ v = 𝟙 _)
    (hc : weakSq c) [Fibration u.left]
    (a b : A ⟶ P) (h : (a ≫ u).left = (b ≫ u).left)
    (h' : (a ≫ v).left = (b ≫ v).left) :
    ∃ t : (S₁).obj A.left ⟶ L.obj T.left,
      value (a ≫ u) (b ≫ u) h - value (a ≫ v) (b ≫ v) h' =
        exitMap A ≫ t ≫ L.map T.hom := by
  obtain ⟨hl,hr⟩ := hc
  have cl : c.left ≫ u.left = 𝟙 _ := congrArg (fun q => q.left) cu
  have wu : WeakEquivalence u.left := weakEquivalence_of_precomp_of_fac cl
  have wi : IsIso (L.map (prod.map u.left u.left)) := by
    apply Localization.inverts L (weakEquivalences Spec₀)
    suffices h : trivialFibrations Spec₀ (prod.map u.left u.left) from h.2
    apply MorphismProperty.limMap
    rintro (_ | _) <;> exact mem_trivialFibrations u.left
  have il := Localization.inverts L (weakEquivalences Spec₀) c.left
    ((weakEquivalence_iff _).mp hl)
  have ir := Localization.inverts L (weakEquivalences Spec₀) c.right
    ((weakEquivalence_iff _).mp hr)
  refine homotopy u v c cu cv ?_ ?_ a b h h'
  · apply (cancel_epi (L.map c.left)).mp
    rw [← L.map_comp,← L.map_comp]
    exact congrArg (fun q => L.map q.left) (cu.trans cv.symm)
  · apply (cancel_epi (L.map c.right)).mp
    rw [← L.map_comp,← L.map_comp]
    exact congrArg (fun q => L.map q.right) (cu.trans cv.symm)

end Joint.Normalized
end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison.Transfer
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison.Transfer.Joint.Projective
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra CategoryTheory.MorphismProperty
local notation "Ar" => CategoryTheory.Arrow
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [ModelCategory C]

def both (W : MorphismProperty C) : MorphismProperty (Ar C) :=
  W.inverseImage CategoryTheory.Arrow.leftFunc ⊓ W.inverseImage CategoryTheory.Arrow.rightFunc

theorem factor (D R : MorphismProperty C) [IsWeakFactorizationSystem D R]
    [D.IsStableUnderCobaseChange] [D.IsStableUnderComposition]
    {A B : Ar C} (f : A ⟶ B) :
    ∃ (Z : Ar C) (i : A ⟶ Z) (q : Z ⟶ B), i ≫ q = f ∧
      (both R).llp i ∧ both D i ∧ both R q := by
  let x := factorizationData D R f.left
  let g := pushout.desc f.right (x.p ≫ B.hom) (by rw [← Category.assoc,x.fac,f.w])
    (f := A.hom) (g := x.i)
  let y := factorizationData D R g
  let m := pushout.inr A.hom x.i ≫ y.i
  let i : A ⟶ CategoryTheory.Arrow.mk m :=
    CategoryTheory.Arrow.homMk' x.i (pushout.inl A.hom x.i ≫ y.i)
      (by unfold m; rw [← Category.assoc,← pushout.condition,Category.assoc])
  have e : m ≫ y.p = x.p ≫ B.hom := by
    unfold m
    rw [Category.assoc,y.fac]
    exact pushout.inr_desc _ _ _
  let q : CategoryTheory.Arrow.mk m ⟶ B := CategoryTheory.Arrow.homMk' x.p y.p e.symm
  have eq : (pushout.inl A.hom x.i ≫ y.i) ≫ y.p = f.right := by
    rw [Category.assoc,y.fac]
    exact pushout.inl_desc _ _ _
  refine ⟨_,i,q,CategoryTheory.Arrow.hom_ext _ _ x.fac eq,?_,
    ⟨x.hi,D.comp_mem _ _ (MorphismProperty.pushout_inl _ _ x.hi) y.hi⟩,x.hp,y.hp⟩
  intro U V p hp
  have hl := hasLiftingProperty_of_wfs x.i p.left x.hi (show R p.left from hp.1)
  have hr := hasLiftingProperty_of_wfs y.i p.right y.hi (show R p.right from hp.2)
  constructor
  intro a b sq
  have s : CommSq a.left x.i p.left b.left :=
    ⟨congrArg (fun k => k.left) sq.w⟩
  let d := pushout.desc a.right (s.lift ≫ U.hom)
    (by rw [← Category.assoc,s.fac_left,a.w]) (f := A.hom) (g := x.i)
  have t : CommSq d y.i p.right b.right := by
    constructor
    apply pushout.hom_ext
    · rw [← Category.assoc,show pushout.inl A.hom x.i ≫ d = a.right from pushout.inl_desc _ _ _,
        ← Category.assoc]
      exact congrArg (fun k => k.right) sq.w
    · rw [← Category.assoc,show pushout.inr A.hom x.i ≫ d = s.lift ≫ U.hom from
          pushout.inr_desc _ _ _,Category.assoc,← p.w,← Category.assoc,s.fac_right,b.w]
      exact Category.assoc _ _ _
  refine ⟨⟨⟨CategoryTheory.Arrow.homMk' s.lift t.lift (by
    unfold m; rw [Category.assoc,t.fac_left]; exact (pushout.inr_desc _ _ _).symm),
    CategoryTheory.Arrow.hom_ext _ _ s.fac_left ?_,
    CategoryTheory.Arrow.hom_ext _ _ s.fac_right t.fac_right⟩⟩⟩
  change (pushout.inl A.hom x.i ≫ y.i) ≫ t.lift = a.right
  rw [Category.assoc,t.fac_left]
  exact pushout.inl_desc _ _ _

variable (C)

local instance fib : CategoryWithFibrations (Ar C) := ⟨both (fibrations C)⟩
local instance weq : CategoryWithWeakEquivalences (Ar C) := ⟨both (weakEquivalences C)⟩
local instance cof : CategoryWithCofibrations (Ar C) := ⟨(both (trivialFibrations C)).llp⟩

local instance two : (weakEquivalences (Ar C)).HasTwoOutOfThreeProperty := by
  change (both (weakEquivalences C)).HasTwoOutOfThreeProperty
  unfold both
  infer_instance

theorem triv {A B : Ar C} (f : A ⟶ B) :
    trivialFibrations (Ar C) f ↔ both (trivialFibrations C) f :=
  ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

local instance model : ModelCategory (Ar C) where
  cm3a := by change (both (weakEquivalences C)).IsStableUnderRetracts; unfold both; infer_instance
  cm3b := by change (both (fibrations C)).IsStableUnderRetracts; unfold both; infer_instance
  cm3c := by change (both (trivialFibrations C)).llp.IsStableUnderRetracts; infer_instance
  cm4a i p hi wi hp := by
    obtain ⟨Z,j,q,e,hj,wj,hq⟩ := factor (trivialCofibrations C) (fibrations C) i
    have w : weakEquivalences (Ar C) j := ⟨wj.1.2,wj.2.2⟩
    have wq : weakEquivalences (Ar C) q :=
      (weakEquivalences (Ar C)).of_precomp j q w (by rw [e]; exact mem_weakEquivalences i)
    have : HasLiftingProperty i q :=
      (mem_cofibrations i) q ((triv C q).mp ⟨hq,wq⟩)
    have r : (both (fibrations C)).llp i :=
      MorphismProperty.of_retract (RetractArrow.ofLeftLiftingProperty e) hj
    exact r p (mem_fibrations p)
  cm4b i p hi hp wp := (mem_cofibrations i) p ((triv C p).mp (mem_trivialFibrations p))
  cm5a := by
    constructor
    intro A B f
    obtain ⟨Z,j,q,e,hj,wj,hq⟩ := factor (trivialCofibrations C) (fibrations C) f
    refine ⟨⟨Z,j,q,e,⟨?_,⟨wj.1.2,wj.2.2⟩⟩,hq⟩⟩
    intro X Y p hp
    exact hj p ⟨hp.1.1,hp.2.1⟩
  cm5b := by
    constructor
    intro A B f
    obtain ⟨Z,j,q,e,hj,_,hq⟩ := factor (cofibrations C) (trivialFibrations C) f
    exact ⟨⟨Z,j,q,e,hj,(triv C q).mpr hq⟩⟩

variable {C}

theorem source (A : Ar C) [IsCofibrant A.left] [Cofibration A.hom] : IsCofibrant A := by
  let I := CategoryTheory.Arrow.mk (𝟙 (⊥_ C))
  let d (X : Ar C) : I ⟶ X :=
    CategoryTheory.Arrow.homMk' (initial.to _) (initial.to _) (initialIsInitial.hom_ext _ _)
  have hi : IsInitial I := IsInitial.ofUniqueHom d fun X m =>
    CategoryTheory.Arrow.hom_ext _ _ (initialIsInitial.hom_ext _ _) (initialIsInitial.hom_ext _ _)
  rw [isCofibrant_iff_of_isInitial (d A) hi,cofibration_iff]
  intro U V p hp
  have h₀ := hasLiftingProperty_of_wfs (initial.to A.left) p.left
    (mem_cofibrations _) (show trivialFibrations C p.left from hp.1)
  have h₁ := hasLiftingProperty_of_wfs A.hom p.right
    (mem_cofibrations _) (show trivialFibrations C p.right from hp.2)
  constructor
  intro a b sq
  have s : CommSq a.left (initial.to A.left) p.left b.left := ⟨initialIsInitial.hom_ext _ _⟩
  have t : CommSq (s.lift ≫ U.hom) A.hom p.right b.right :=
    ⟨by rw [Category.assoc,← p.w,← Category.assoc,s.fac_right,b.w]⟩
  exact ⟨⟨⟨CategoryTheory.Arrow.homMk' s.lift t.lift t.fac_left.symm,
    hi.hom_ext _ _, CategoryTheory.Arrow.hom_ext _ _ s.fac_right t.fac_right⟩⟩⟩

theorem target (B : Ar C) [IsFibrant B.left] [IsFibrant B.right] : IsFibrant B := by
  let I := CategoryTheory.Arrow.mk (𝟙 (⊤_ C))
  let d (X : Ar C) : X ⟶ I :=
    CategoryTheory.Arrow.homMk' (terminal.from _) (terminal.from _) (terminalIsTerminal.hom_ext _ _)
  have hi : IsTerminal I := IsTerminal.ofUniqueHom d fun X m =>
    CategoryTheory.Arrow.hom_ext _ _ (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)
  rw [isFibrant_iff_of_isTerminal (d B) hi,fibration_iff]
  exact ⟨mem_fibrations (terminal.from B.left),mem_fibrations (terminal.from B.right)⟩

theorem paths (W : MorphismProperty (Ar C)) (hw : W = both (weakEquivalences C))
    {A T : Ar C} [IsCofibrant A.left] [Cofibration A.hom] [IsFibrant T.left] [IsFibrant T.right]
    (a b a' b' : A ⟶ T) (ha : W.Q.map a = W.Q.map a') (hb : W.Q.map b = W.Q.map b') :
    ∃ (P : Ar C) (u v : P ⟶ T) (c : T ⟶ P) (r s : A ⟶ P),
      c ≫ u = 𝟙 _ ∧ c ≫ v = 𝟙 _ ∧ W c ∧ Fibration u.left ∧
      r ≫ u = a ∧ s ≫ u = b ∧ r ≫ v = a' ∧ s ≫ v = b' := by
  subst W
  have := source A
  have := target T
  obtain ⟨P,_⟩ := PathObject.exists_very_good T
  let r := ((RightHomotopyRel.iff_map_eq (weakEquivalences (Ar C)).Q A T).mpr ha).rightHomotopy P
  let s := ((RightHomotopyRel.iff_map_eq (weakEquivalences (Ar C)).Q A T).mpr hb).rightHomotopy P
  exact ⟨_,P.p₀,P.p₁,P.ι,r.h,s.h,P.ι_p₀,P.ι_p₁,mem_weakEquivalences P.ι,
    (fibration_iff _).mpr (mem_fibrations P.p₀).1,r.h₀,s.h₀,r.h₁,s.h₁⟩

theorem resolve_source (A : Ar C) :
    ∃ (B : Ar C) (i : B ⟶ A), both (weakEquivalences C) i ∧ IsCofibrant B.left ∧
      Cofibration B.hom ∧ ∀ (U : Ar C) [IsCofibrant U.left] [Cofibration U.hom]
        (f : U ⟶ A), ∃ g : U ⟶ B, g ≫ i = f := by
  let x := factorizationData (cofibrations C) (trivialFibrations C) (initial.to A.left)
  let y := factorizationData (cofibrations C) (trivialFibrations C) (x.p ≫ A.hom)
  let i : CategoryTheory.Arrow.mk y.i ⟶ A := CategoryTheory.Arrow.homMk' x.p y.p y.fac.symm
  have ht := (triv C i).mpr ⟨x.hp,y.hp⟩
  refine ⟨_,i,ht.2,(isCofibrant_iff_of_isInitial x.i initialIsInitial).mpr
    ((cofibration_iff _).mpr x.hi),(cofibration_iff _).mpr y.hi,?_⟩
  intro U _ _ f
  have := source U
  have := hasLiftingProperty_of_wfs (initial.to U) i (mem_cofibrations _) ht
  have sq : CommSq (initial.to _) (initial.to U) i f := ⟨initialIsInitial.hom_ext _ _⟩
  exact ⟨sq.lift,sq.fac_right⟩

theorem resolve_target (T : Ar C) :
    ∃ (B : Ar C) (i : T ⟶ B), both (weakEquivalences C) i ∧ IsFibrant B.left ∧
      IsFibrant B.right ∧ ∀ (V : Ar C) [IsFibrant V.left] [IsFibrant V.right]
        (f : T ⟶ V), ∃ g : B ⟶ V, i ≫ g = f := by
  let I := CategoryTheory.Arrow.mk (𝟙 (⊤_ C))
  let d : T ⟶ I :=
    CategoryTheory.Arrow.homMk' (terminal.from _) (terminal.from _) (terminalIsTerminal.hom_ext _ _)
  let y := factorizationData (trivialCofibrations (Ar C)) (fibrations (Ar C)) d
  refine ⟨_,y.i,y.hi.2,(isFibrant_iff_of_isTerminal y.p.left terminalIsTerminal).mpr
    ((fibration_iff _).mpr y.hp.1),(isFibrant_iff_of_isTerminal y.p.right terminalIsTerminal).mpr
    ((fibration_iff _).mpr y.hp.2),?_⟩
  intro V _ _ f
  have := target V
  have := hasLiftingProperty_of_wfs y.i (terminal.from V) y.hi (mem_fibrations _)
  have sq : CommSq f y.i (terminal.from V) (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
  exact ⟨sq.lift,sq.fac_left⟩
end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison.Transfer.Joint.Projective
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison.Transfer
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy
open OrthogonalComparison OrthogonalSpec ConvolutionSpec
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableExcision.Specs StableConesSpec
namespace Joint.Normalized
open HomotopicalAlgebra
local notation "Sq" => CategoryTheory.Arrow
local notation "S₁" => (suspensionFunctor ⋙ L)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
variable {A T U V : Sq Spec₀} [p : Preadditive H]

def Through (A T : Sq Spec₀) (k : cofib.obj A ⟶ L.obj T.right) : Prop :=
  ∃ t : (S₁).obj A.left ⟶ L.obj T.left, k = exitMap A ≫ t ≫ L.map T.hom

section
variable [ModelCategory Spec₀] [L.IsLocalization (weakEquivalences Spec₀)]
    (hw : pointwise = weakSq)
include hw

theorem change_representatives
    [IsCofibrant A.left] [Cofibration A.hom] [IsFibrant T.left] [IsFibrant T.right]
    (a b a' b' : A ⟶ T) (h : a.left = b.left) (h' : a'.left = b'.left)
    (ha : Q.map a = Q.map a') (hb : Q.map b = Q.map b') :
    Through A T (value a b h - value a' b' h') := by
  have e : pointwise = Projective.both (weakEquivalences Spec₀) := by
    rw [hw]
    funext X Y f
    apply propext
    change WeakEquivalence f.left ∧ WeakEquivalence f.right ↔
      weakEquivalences Spec₀ f.left ∧ weakEquivalences Spec₀ f.right
    rw [weakEquivalence_iff,weakEquivalence_iff]
  obtain ⟨P,u,v,c,r,s,cu,cv,wc,_,rfl,rfl,rfl,rfl⟩ := Projective.paths pointwise e a b a' b' ha hb
  rw [hw] at wc
  exact path_difference u v c cu cv wc r s h h'

theorem strict_comparison [IsCofibrant U.left] [Cofibration U.hom]
    [IsFibrant V.left] [IsFibrant V.right]
    (a b : A ⟶ T) (h : a.left = b.left)
    (a' b' : U ⟶ V) (h' : a'.left = b'.left) (i : U ⟶ A) (j : T ⟶ V)
    (ha : Q.map i ≫ Q.map a ≫ Q.map j = Q.map a')
    (hb : Q.map i ≫ Q.map b ≫ Q.map j = Q.map b') :
    Through U V (cofib.map i ≫ value a b h ≫ L.map j.right - value a' b' h') := by
  rw [value_post,value_pre]
  apply change_representatives hw
  · rw [Q.map_comp,Q.map_comp,ha]
  · rw [Q.map_comp,Q.map_comp,hb]
end

theorem reflect_through (i : U ⟶ A) (j : T ⟶ V) (hi : pointwise i) (hj : pointwise j)
    (d : cofib.obj A ⟶ L.obj T.right)
    (hd : Through U V (cofib.map i ≫ d ≫ L.map j.right)) : Through A T d := by
  have ci := invert i hi.1 hi.2
  have jl : IsIso (L.map j.left) := Sequential.stableEquivalences.Q_inverts _ hj.1
  have jr : IsIso (L.map j.right) := Sequential.stableEquivalences.Q_inverts _ hj.2
  have il : IsIso (L.map i.left) := Sequential.stableEquivalences.Q_inverts _ hi.1
  have si : IsIso ((S₁).map i.left) := by
    obtain ⟨S,⟨α⟩,_⟩ := Triangles.suspensionEquivalence.{0}
    rw [NatIso.isIso_map_iff α,CategoryTheory.Functor.comp_map]
    infer_instance
  obtain ⟨t,ht⟩ := hd
  refine ⟨inv ((S₁).map i.left) ≫ t ≫ inv (L.map j.left),?_⟩
  apply (cancel_epi (cofib.map i)).mp
  apply (cancel_mono (L.map j.right)).mp
  rw [Category.assoc,ht,← Category.assoc (cofib.map i),map_exit]
  simp only [Category.assoc,IsIso.hom_inv_id_assoc]
  rw [← L.map_comp,← j.w,L.map_comp,IsIso.inv_hom_id_assoc]

section
variable [ModelCategory Spec₀] [L.IsLocalization (weakEquivalences Spec₀)]

def Good (f g : Q.obj A ⟶ Q.obj T) (d : cofib.obj A ⟶ L.obj T.right) : Prop :=
  ∀ (X Y : Sq Spec₀) [IsCofibrant X.left] [Cofibration X.hom] [IsFibrant Y.left]
    [IsFibrant Y.right] (i : X ⟶ A) (j : T ⟶ Y) (a b : X ⟶ Y) (h : a.left = b.left),
    Q.map i ≫ f ≫ Q.map j = Q.map a → Q.map i ≫ g ≫ Q.map j = Q.map b →
    Through X Y (cofib.map i ≫ d ≫ L.map j.right - value a b h)

variable (hw : pointwise = weakSq)
include hw

theorem is_pointwise (i : A ⟶ T) (hi : Projective.both (weakEquivalences Spec₀) i) :
    pointwise i := by
  rw [hw]
  exact ⟨(weakEquivalence_iff _).mpr hi.1,(weakEquivalence_iff _).mpr hi.2⟩

theorem exists_good (f g : Q.obj A ⟶ Q.obj T) (h : Left.map f = Left.map g) :
    ∃ d : cofib.obj A ⟶ L.obj T.right, into A ≫ d = Right.map f - Right.map g ∧
      d ≫ into T = Cone.map f - Cone.map g ∧ Good (A := A) (T := T) f g d := by
  obtain ⟨X,i,hi,_,_,li⟩ := Projective.resolve_source A
  obtain ⟨Y,j,hj,_,_,lj⟩ := Projective.resolve_target T
  have iw := is_pointwise hw i hi
  have jw := is_pointwise hw j hj
  obtain ⟨a,b,e,ha,hb⟩ := represent_pair pointwise hw L Left
    (fun u v e => by rwa [Left_map,Left_map] at e)
    (Q.map i ≫ f ≫ Q.map j) (Q.map i ≫ g ≫ Q.map j) (by simp only [CategoryTheory.Functor.map_comp,h])
  have ci := invert i iw.1 iw.2
  have cj := invert j jw.1 jw.2
  have ri : IsIso (L.map i.right) := Sequential.stableEquivalences.Q_inverts _ iw.2
  have rj : IsIso (L.map j.right) := Sequential.stableEquivalences.Q_inverts _ jw.2
  let d := inv (cofib.map i) ≫ value a b e ≫ inv (L.map j.right)
  have hd : cofib.map i ≫ d ≫ L.map j.right = value a b e := by
    unfold d
    simp only [Category.assoc,IsIso.inv_hom_id,Category.comp_id,IsIso.hom_inv_id_assoc]
  refine ⟨d,?_,?_,?_⟩
  · apply (cancel_epi (L.map i.right)).mp
    apply (cancel_mono (L.map j.right)).mp
    rw [← Category.assoc,← into_map,Category.assoc,Category.assoc,hd,into_value,
      ← Right_map a,← Right_map b,ha,hb]
    simp only [CategoryTheory.Functor.map_comp,Right_map,Preadditive.comp_sub,Preadditive.sub_comp,Category.assoc]
  · apply (cancel_epi (cofib.map i)).mp
    apply (cancel_mono (cofib.map j)).mp
    rw [Category.assoc,Category.assoc,into_map,← Category.assoc d,← Category.assoc,hd,value_into,
      ← Cone_map a,← Cone_map b,ha,hb]
    simp only [CategoryTheory.Functor.map_comp,Cone_map,Preadditive.comp_sub,Preadditive.sub_comp,Category.assoc]
  intro R S _ _ _ _ u v r s k er es
  obtain ⟨l,hl⟩ := li R u
  obtain ⟨m,hm⟩ := lj S v
  subst u v
  rw [cofib.map_comp,show (j ≫ m).right = j.right ≫ m.right from rfl,L.map_comp,
    Category.assoc,← Category.assoc d,← Category.assoc (cofib.map i),hd]
  apply strict_comparison hw
  · rw [ha]; simpa only [Q.map_comp,Category.assoc] using er
  · rw [hb]; simpa only [Q.map_comp,Category.assoc] using es
end

theorem Through.sub {d e : cofib.obj A ⟶ L.obj T.right} (hd : Through A T d)
    (he : Through A T e) : Through A T (d-e) := by
  obtain ⟨s,rfl⟩ := hd
  obtain ⟨t,rfl⟩ := he
  exact ⟨s-t,by rw [Preadditive.sub_comp,Preadditive.comp_sub]⟩

section
variable [ModelCategory Spec₀] [L.IsLocalization (weakEquivalences Spec₀)]
    (hw : pointwise = weakSq)
include hw

theorem good_comparison {f g : Q.obj A ⟶ Q.obj T} {f' g' : Q.obj U ⟶ Q.obj V}
    {d : cofib.obj A ⟶ L.obj T.right} {e : cofib.obj U ⟶ L.obj V.right}
    (h : Left.map f = Left.map g) (hd : Good (A := A) (T := T) f g d)
    (he : Good (A := U) (T := V) f' g' e)
    (i : A ⟶ U) (j : T ⟶ V)
    (hf : f ≫ Q.map j = Q.map i ≫ f') (hg : g ≫ Q.map j = Q.map i ≫ g') :
    Through A V (d ≫ L.map j.right - cofib.map i ≫ e) := by
  obtain ⟨X,l,hl,_,_,_⟩ := Projective.resolve_source A
  obtain ⟨Y,m,hm,_,_,_⟩ := Projective.resolve_target V
  apply reflect_through l m (is_pointwise hw l hl) (is_pointwise hw m hm)
  obtain ⟨a,b,k,ha,hb⟩ := represent_pair pointwise hw L Left
    (fun u v e => by rwa [Left_map,Left_map] at e)
    (Q.map l ≫ f ≫ Q.map (j ≫ m)) (Q.map l ≫ g ≫ Q.map (j ≫ m))
    (by simp only [CategoryTheory.Functor.map_comp,h])
  have x := hd X Y l (j ≫ m) a b k ha.symm hb.symm
  have y := he X Y (l ≫ i) m a b k (by rw [ha,Q.map_comp,Q.map_comp,
    ← Category.assoc f,hf,Category.assoc,Category.assoc]) (by
    rw [hb,Q.map_comp,Q.map_comp,← Category.assoc g,hg,Category.assoc,Category.assoc])
  have z := x.sub y
  rw [sub_sub_sub_cancel_right,show (j ≫ m).right = j.right ≫ m.right from rfl,
    L.map_comp,cofib.map_comp,Category.assoc] at z
  simp only [Preadditive.sub_comp,Preadditive.comp_sub,Category.assoc] at z ⊢
  exact z
end

structure Selection where
  lift : ∀ (A T : Sq Spec₀) (f g : Q.obj A ⟶ Q.obj T), Left.map f = Left.map g →
    (cofib.obj A ⟶ L.obj T.right)
  source : ∀ A T f g h, into A ≫ lift A T f g h = Right.map f - Right.map g
  target : ∀ A T f g h, lift A T f g h ≫ into T = Cone.map f - Cone.map g
  compare : ∀ A T U V f g h f' g' h' (i : A ⟶ U) (j : T ⟶ V),
    f ≫ Q.map j = Q.map i ≫ f' → g ≫ Q.map j = Q.map i ≫ g' →
    Through A V (lift A T f g h ≫ L.map j.right - cofib.map i ≫ lift U V f' g' h')

theorem selection_exists : Nonempty Selection := by
  obtain ⟨_,_,_,_,_,_,_,_,M,hw,_,_,hl⟩ := StableModel.both.{0}.1
  let : ModelCategory Spec₀ := M
  have : L.IsLocalization (weakEquivalences Spec₀) := hl
  have eq : pointwise = weakSq := by
    funext X Y u
    apply propext
    change _ ↔ WeakEquivalence u.left ∧ WeakEquivalence u.right
    rw [weakEquivalence_iff,weakEquivalence_iff,hw]
    rfl
  choose d hd kd gd using fun (X Y : Sq Spec₀) (f g : Q.obj X ⟶ Q.obj Y) h =>
    exists_good (A := X) (T := Y) eq f g h
  refine ⟨⟨d,hd,kd,?_⟩⟩
  intro X Y Z W f g h f' g' h' i j hf hg
  exact good_comparison eq h (gd X Y f g h) (gd Z W f' g' h') i j hf hg
end Joint.Normalized
end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison.Transfer
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison.Transfer
open BottSpaceSpec ThomFunctorSpec Filtration Filtration.Reedy
open OrthogonalComparison OrthogonalSpec ConvolutionSpec
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open JointGeometry.StableExcision.Specs StableConesSpec
namespace Legs
open Localization.Construction Joint.Normalized
local notation "J₀" => Filtration.Index
open TelescopeSpec (next)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
local instance : HasColimitsOfSize.{0,0} Sp.{0} := LevelModel.orthColimits

variable {X Y X' Y' : Reedy.Diagram}
variable [p : Preadditive H]

def stepSquare (X : Reedy.Diagram) (i : J₀) : (legs i).obj X ⟶ (legs (next i)).obj X :=
  CategoryTheory.Arrow.homMk' (restriction.map ((replace.obj X).map (TelescopeSpec.step i)))
    (𝟙 _) (by rw [Category.comp_id]; exact (c X).w _)

def stepNat (i : J₀) : W.Q ⋙ locLeg i ⟶ W.Q ⋙ locLeg (next i) where
  app X := Joint.Q.map (stepSquare X i)
  naturality X Y u := by
    change (locLeg i).map (W.Q.map u) ≫ _ = _ ≫ (locLeg _).map (W.Q.map u)
    rw [locLeg_map,locLeg_map,← Joint.Q.map_comp,← Joint.Q.map_comp]
    apply congrArg Joint.Q.map
    apply CategoryTheory.Arrow.hom_ext
    · exact edge_square u i
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem loc_step (i : J₀) (f : W.Q.obj X ⟶ W.Q.obj Y) :
    (locLeg i).map f ≫ Joint.Q.map (stepSquare Y i) =
      Joint.Q.map (stepSquare X i) ≫ (locLeg (next i)).map f := by
  have h := (natTransExtension (stepNat i)).naturality f
  rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
    NatTransExtension.app_eq] at h
  exact h

variable (S : Selection) (D : DayModel)
variable (i : J₀) (f g : W.Q.obj X ⟶ W.Q.obj Y)

include D in
theorem left_equal (e : (evaluate i).map f = (evaluate i).map g) :
    Joint.Left.map ((locLeg i).map f) = Joint.Left.map ((locLeg i).map g) := by
  have hs (u : W.Q.obj X ⟶ W.Q.obj Y) :
      Joint.Left.map ((locLeg i).map u) ≫ (sourceIso D Y i).hom =
        (sourceIso D X i).hom ≫ D.e.inverse.map ((evaluate i).map u) := by
    have h := (natTransExtension (src D i)).naturality u
    rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
      NatTransExtension.app_eq] at h
    exact h
  rw [← cancel_mono (sourceIso D Y i).hom,hs,hs,e]

def chosen (e : (evaluate i).map f = (evaluate i).map g) :
    rel (c X) i ⟶ L.obj (out.obj Y) :=
  S.lift ((legs i).obj X) ((legs i).obj Y) ((locLeg i).map f) ((locLeg i).map g)
    (left_equal D i f g e)

theorem chosen_step (e : (evaluate i).map f = (evaluate i).map g)
    (e' : (evaluate (next i)).map f = (evaluate (next i)).map g) :
    ∃ t : (suspensionFunctor ⋙ L).obj ((node i).obj X) ⟶ L.obj ((node (next i)).obj Y),
      chosen S D i f g e - advance (c X) i ≫ chosen S D (next i) f g e' =
        bd (c X) i ≫ t ≫ L.map ((c Y).ι.app (next i)) := by
  have h := S.compare ((legs i).obj X) ((legs i).obj Y)
    ((legs (next i)).obj X) ((legs (next i)).obj Y)
    _ _ (left_equal D i f g e) _ _ (left_equal D (next i) f g e')
    (stepSquare X i) (stepSquare Y i) (loc_step i f) (loc_step i g)
  rw [show (stepSquare Y i).right = 𝟙 _ from rfl,L.map_id,Category.comp_id] at h
  exact h

theorem chosen_map (e : (evaluate i).map f = (evaluate i).map g)
    (f' g' : W.Q.obj X' ⟶ W.Q.obj Y') (e' : (evaluate i).map f' = (evaluate i).map g')
    (u : X ⟶ X') (v : Y ⟶ Y') (hf : f ≫ W.Q.map v = W.Q.map u ≫ f')
    (hg : g ≫ W.Q.map v = W.Q.map u ≫ g') :
    ∃ t : (suspensionFunctor ⋙ L).obj ((node i).obj X) ⟶ L.obj ((node i).obj Y'),
      chosen S D i f g e ≫ L.map (out.map v) - (show rel (c X) i ⟶ L.obj (out.obj Y') from (cones i).map u ≫ chosen S D i f' g' e') =
        bd (c X) i ≫ t ≫ L.map ((c Y').ι.app i) := by
  apply S.compare ((legs i).obj X) ((legs i).obj Y) ((legs i).obj X') ((legs i).obj Y')
    _ _ (left_equal D i f g e) _ _ (left_equal D i f' g' e') ((legs i).map u) ((legs i).map v)
  · rw [← locLeg_map,← locLeg_map,← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp,hf]
  · rw [← locLeg_map,← locLeg_map,← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp,hg]
theorem chosen_src (e : (evaluate i).map f = (evaluate i).map g) :
    RelativeTower.inc (c X) i ≫ chosen S D i f g e =
      Joint.Right.map ((locLeg i).map f) - Joint.Right.map ((locLeg i).map g) :=
  S.source ((legs i).obj X) ((legs i).obj Y) _ _ (left_equal D i f g e)

theorem chosen_aug {A T : Augmented}
    (a b : W.Q.obj A.diagram ⟶ W.Q.obj T.diagram) (e : (evaluate i).map a = (evaluate i).map b) :
    let t := (augIso i A).inv ≫ chosen S D i a b e ≫ L.map (augSquare i T).right
    (D.loc.hom.app A.cone.pt ≫ into (legOf i A)) ≫ t =
      (D.e.inverse.map (Augmented.descend (A := A) (B := T) a) -
       D.e.inverse.map (Augmented.descend (A := A) (B := T) b)) ≫ D.loc.hom.app T.cone.pt := by
  have hr (u : W.Q.obj A.diagram ⟶ W.Q.obj T.diagram) :
      D.e.inverse.map (realize.map u) ≫ D.loc.hom.app (total.obj T.diagram) =
        D.loc.hom.app (total.obj A.diagram) ≫ Joint.Right.map ((locLeg i).map u) := by
    have h := (natTransExtension (dst D i)).naturality u
    rw [natTransExtension_app,natTransExtension_app,NatTransExtension.app_eq,
      NatTransExtension.app_eq] at h
    exact h
  have ht : D.loc.hom.app (total.obj T.diagram) ≫ L.map (augSquare i T).right =
      D.e.inverse.map (orthQ.map (augment T.cone)) ≫ D.loc.hom.app T.cone.pt :=
    (D.loc.hom.naturality (augment T.cone)).symm
  have := A.iso
  dsimp only
  apply (cancel_epi (D.e.inverse.map (orthQ.map (augment A.cone)))).mp
  rw [← Category.assoc,← Category.assoc (D.e.inverse.map _) (D.loc.hom.app _)]
  change (toTotal D A ≫ _) ≫ _ = _
  rw [toTotal_into,Category.assoc,Iso.hom_inv_id_assoc,Category.assoc,
    ← Category.assoc (RelativeTower.inc _ _),chosen_src,← Category.assoc,
    Preadditive.comp_sub,← hr,← hr,Preadditive.sub_comp,Category.assoc,Category.assoc,
    ht,Preadditive.sub_comp,Preadditive.comp_sub]
  simp only [← Category.assoc,← Functor.map_comp,Augmented.descend,
    IsIso.hom_inv_id,Category.id_comp]
end Legs

namespace Fixed
local notation "J₀" => Filtration.Index
variable [p : Preadditive H]
open TelescopeSpec (next)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 460000
set_option linter.unusedSectionVars false
local instance : HasColimitsOfSize.{0,0} Sp.{0} := LevelModel.orthColimits
open UnitDescent FilteredTrace Joint.Normalized Enriched
variable {B : BU} (M : Realization B) (F : BottSystem B) (w : M.Invariance)
  (S : Selection) (P : Base B) (i : J₀)
local notation "C₀" => construction F M w
variable (hi : Covered (construction F M w).exhaustion (point B) i)

def pre := (cofiberIso M F w P i).inv ≫ cofib.map (enterArrow P i C₀ hi) ≫
  (augIso i (input C₀ P)).inv

def post := L.map (augSquare i (unary P C₀)).right ≫ (roundTrip.app (M.obj P).E).hom

def raw := Legs.chosen S (C₀).day i (comparison M F w P true) (comparison M F w P false)
  (left.canonical_node C₀ w P i)

def value : rel (Support.partCone M (C₀).exhaustion P) i ⟶ M.T P := pre M F w P i hi ≫ raw M F w S P i ≫ post M F w P i

theorem lift : projectTo M F w i P ≫ value M F w S P i hi = defect M F w P := by
  let C := C₀
  let r := (resolved M C.day P).iso
  let z := (unwrap C.day r).hom
  let a := enterArrow P i C hi
  let j := original M i C.exhaustion P
  have ht := Legs.chosen_aug S C.day i (A := input C P) (T := unary P C)
    (comparison M F w P true) (comparison M F w P false) (left.canonical_node C w P i)
  have en : (C.day.loc.hom.app (unary P C).cone.pt ≫ into (legOf i (unary P C))) ≫
      cofib.map a = C.day.e.inverse.map (orthQ.map (left.enter C P)) ≫
        (C.day.loc.hom.app (input C P).cone.pt ≫ into (legOf i (input C P))) := by
    rw [Category.assoc,into_map,← Category.assoc,← Category.assoc]
    exact congrArg (· ≫ into (legOf i (input C P))) (C.day.loc.hom.naturality (left.enter C P)).symm
  have comp (b : Bool) :
      (C.day.e.inverse.map (orthQ.map (left.enter C P)) ≫
        C.day.e.inverse.map (Augmented.descend (A := input C P) (B := unary P C)
          (comparison M F w P b))) ≫ z =
        z ≫ leftMap F M w P b ≫ (leftTransport M F w P).hom := by
    rw [← Functor.map_comp]
    exact unwrap_comm C.day r r (computes M F w P b)
  have ex : z ≫ into j =
      (C.day.loc.hom.app (unary P C).cone.pt ≫ into (legOf i (unary P C))) ≫
        (cofiberIso M F w P i).hom := by
    rw [show z = _ from unwrap_eq M F w P,Category.assoc,Category.assoc]
    exact congrArg (_ ≫ ·) (fromDerived_into j).symm
  let t := (augIso i (input C P)).inv ≫ raw M F w S P i ≫ L.map (augSquare i (unary P C)).right
  have hv : value M F w S P i hi =
      (cofiberIso M F w P i).inv ≫ cofib.map a ≫ t ≫ (roundTrip.app (M.obj P).E).hom := by
    simp only [value,pre,post,t,Category.assoc]
    rfl
  apply (cancel_epi z).mp
  change z ≫ into j ≫ _ = _
  rw [hv,← Category.assoc,ex,Category.assoc,Iso.hom_inv_id_assoc,← Category.assoc,en,
    Category.assoc,← Category.assoc _ t]
  erw [ht,Category.assoc,← unwrap_eq M F w P,
    Preadditive.sub_comp,Preadditive.comp_sub,← Category.assoc,← Category.assoc _ _ z,
    comp,comp,defect,Preadditive.sub_comp,Preadditive.comp_sub]

local notation "ΣL" => (suspensionFunctor ⋙ L)
local notation "Sq" => CategoryTheory.Arrow

theorem inv_exit {A T : Sq Spec₀} (u : A ⟶ T) (h : convenientStableEquivalence u.left)
    (e : cofib.obj A ≅ cofib.obj T) (he : e.hom = cofib.map u) :
    ∃ k, e.inv ≫ exitMap A = exitMap T ≫ k := by
  have il : IsIso (L.map u.left) := Sequential.stableEquivalences.Q_inverts _ h
  have si : IsIso ((ΣL).map u.left) := by
    obtain ⟨S,⟨α⟩,_⟩ := Triangles.suspensionEquivalence.{0}
    rw [NatIso.isIso_map_iff α,CategoryTheory.Functor.comp_map]
    infer_instance
  refine ⟨inv ((ΣL).map u.left),?_⟩
  rw [← cancel_epi e.hom,Iso.hom_inv_id_assoc,← Category.assoc,he,map_exit,
    Category.assoc,IsIso.hom_inv_id,Category.comp_id]

theorem derived_exit (A : Sq Spec₀) :
    ∃ k, (fromDerived A).inv ≫ exitMap (derive.mapArrow.obj A) = exitMap A ≫ k := by
  let u := ((Functor.mapArrowFunctor _ _).map projection.{0}).app A
  let v := ((Functor.mapArrowFunctor _ _).map forward).app A
  obtain ⟨k,hk⟩ := inv_exit u (replaced _).2 (backIso A) rfl
  refine ⟨k ≫ (ΣL).map v.left,?_⟩
  change ((backIso A).inv ≫ cofib.map v) ≫ exitMap (derive.mapArrow.obj A) = _
  erw [Category.assoc,map_exit v,← Category.assoc,hk,Category.assoc]
  rfl

theorem pre_exit :
    ∃ k, pre M F w P i hi ≫ bd (c (input C₀ P).diagram) i =
      bd (Support.partCone M (C₀).exhaustion P) i ≫ k := by
  obtain ⟨k,hk⟩ := inv_exit (augSquare i (input C₀ P)) (project_weak _ i)
    (augIso i (input C₀ P)) rfl
  obtain ⟨l,hl⟩ := derived_exit (original M i (C₀).exhaustion P)
  let a := enterArrow P i C₀ hi
  refine ⟨l ≫ (ΣL).map a.left ≫ k,?_⟩
  change ((cofiberIso M F w P i).inv ≫ cofib.map a ≫ (augIso i (input C₀ P)).inv) ≫
    exitMap (CategoryTheory.Arrow.mk ((c (input C₀ P).diagram).ι.app i)) = _
  rw [Category.assoc,Category.assoc,hk,← Category.assoc (cofib.map a),map_exit,
    Category.assoc,← Category.assoc]
  erw [hl,Category.assoc]
  rfl

theorem post_inc :
    ∃ l, L.map ((c (unary P C₀).diagram).ι.app i) ≫ post M F w P i =
      l ≫ M.arrow (Filtration.inc (C₀).exhaustion P i) := by
  let a := augSquare i (unary P C₀)
  let j := original M i (C₀).exhaustion P
  have e : L.map (derive.map j.hom) ≫ (roundTrip.app j.right).hom =
      (roundTrip.app j.left).hom ≫ L.map j.hom := roundTrip.hom.naturality j.hom
  refine ⟨L.map a.left ≫ (roundTrip.app j.left).hom,?_⟩
  change L.map _ ≫ L.map a.right ≫ (roundTrip.app j.right).hom = _
  erw [← Category.assoc,← L.map_comp,← a.w,L.map_comp,Category.assoc,e]
  rw [Category.assoc (L.map a.left)]
  rfl

variable (hj : Covered (construction F M w).exhaustion (point B) (next i))

theorem pre_step :
    advance (Support.partCone M (C₀).exhaustion P) i ≫ pre M F w P (next i) hj =
      pre M F w P i hi ≫ advance (c (input C₀ P).diagram) i := by
  apply (cancel_epi (cofiberIso M F w P i).hom).mp
  apply (cancel_mono (augIso (next i) (input C₀ P)).hom).mp
  unfold pre
  rw [← Category.assoc,← cofiber_step]
  simp only [Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id,Category.comp_id,aug_step,Iso.inv_hom_id_assoc]
  rw [← cofib.map_comp,enter_step,cofib.map_comp]

variable {U V : Base B} (u : ThomFunctorSpec.Over U V)

theorem pre_map :
    Support.overMap M (C₀).exhaustion i u ≫ pre M F w V i hi =
      pre M F w U i hi ≫ (cones i).map (actOn C₀ u) := by
  have h : cofib.map (unaryArrow i C₀ u) ≫ (cofiberIso M F w V i).hom =
      (cofiberIso M F w U i).hom ≫ Support.overMap M (C₀).exhaustion i u :=
    fromDerived_nat (squareOf M i u (C₀).exhaustion)
  have e := aug_natural i (A := input C₀ U) (B' := input C₀ V) (actOn C₀ u)
    (fullAction C₀ u) (action_square C₀ u)
  have k : (cones i).map (actOn C₀ u) ≫ (augIso i (input C₀ V)).hom =
      (augIso i (input C₀ U)).hom ≫ cofib.map (inputArrow i C₀ u) := by
    rw [← localized_map]
    exact e
  apply (cancel_epi (cofiberIso M F w U i).hom).mp
  apply (cancel_mono (augIso i (input C₀ V)).hom).mp
  unfold pre
  rw [← Category.assoc,← h]
  simp only [Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id,Category.comp_id,k,Iso.inv_hom_id_assoc]
  rw [← cofib.map_comp,enter_natural,cofib.map_comp]

theorem post_map :
    post M F w U i ≫ M.arrow u =
      L.map (out.map (unaryMap C₀ u)) ≫ post M F w V i := by
  have h : L.map (out.map (unaryMap C₀ u)) ≫ L.map (augSquare i (unary V C₀)).right =
      L.map (augSquare i (unary U C₀)).right ≫ L.map (derive.map (M.map u)) := by
    rw [← L.map_comp,← L.map_comp]
    apply congrArg L.map
    change restriction.map (total.map (unaryMap C₀ u)) ≫ restriction.map _ =
      restriction.map _ ≫ restriction.map (derived.map (M.map u))
    rw [← restriction.map_comp,← restriction.map_comp,augment_natural (unary U C₀).cone (unary V C₀).cone (unaryMap C₀ u) (derived.map (M.map u)) (unary_square C₀ u)]
  unfold post
  rw [Category.assoc,← Category.assoc (L.map (out.map _)),h,Category.assoc]
  exact congrArg (_ ≫ ·) (roundTrip.hom.naturality (M.map u)).symm

theorem transport_gap (Q : Base B) (j : J₀)
    (k : rel (c (input C₀ P).diagram) i ⟶ L.obj (out.obj (unary Q C₀).diagram))
    (hk : ∃ t, k = bd (c (input C₀ P).diagram) i ≫ t ≫
      L.map ((c (unary Q C₀).diagram).ι.app j)) :
    ∃ t, pre M F w P i hi ≫ k ≫ post M F w Q j =
      bd (Support.partCone M (C₀).exhaustion P) i ≫ t ≫ M.arrow (Filtration.inc (C₀).exhaustion Q j) := by
  obtain ⟨t,rfl⟩ := hk
  obtain ⟨a,ha⟩ := pre_exit M F w P i hi
  obtain ⟨b,hb⟩ := post_inc M F w Q j
  refine ⟨a ≫ t ≫ b,?_⟩
  rw [Category.assoc,Category.assoc,hb,← Category.assoc,ha]
  simp only [Category.assoc]

theorem vertical_gap :
    ∃ t, value M F w S P i hi - advance (Support.partCone M (C₀).exhaustion P) i ≫
      value M F w S P (next i) hj =
        bd (Support.partCone M (C₀).exhaustion P) i ≫ t ≫ M.arrow (Filtration.inc (C₀).exhaustion P (next i)) := by
  have h := Legs.chosen_step S (C₀).day i (comparison M F w P true) (comparison M F w P false)
    (left.canonical_node C₀ w P i) (left.canonical_node C₀ w P (next i))
  have e := transport_gap M F w P i hi P (next i) _ h
  rw [Preadditive.sub_comp,Preadditive.comp_sub,Category.assoc _ (Legs.chosen _ _ _ _ _ _),
    ← Category.assoc _ (advance _ _),← pre_step,Category.assoc] at e
  exact e

theorem horizontal_gap :
    ∃ t, value M F w S U i hi ≫ M.arrow u - Support.overMap M (C₀).exhaustion i u ≫
      value M F w S V i hi =
        bd (Support.partCone M (C₀).exhaustion U) i ≫ t ≫ M.arrow (Filtration.inc (C₀).exhaustion V i) := by
  have h := Legs.chosen_map S (C₀).day i (comparison M F w U true) (comparison M F w U false)
    (left.canonical_node C₀ w U i) (comparison M F w V true) (comparison M F w V false)
    (left.canonical_node C₀ w V i) (actOn C₀ u) (unaryMap C₀ u)
    (left.composite_natural w C₀ u).symm (left.canonical_natural C₀ w u).symm
  have e := transport_gap M F w U i hi V i _ h
  simp only [Preadditive.sub_comp,Preadditive.comp_sub,Category.assoc] at e
  unfold value
  rw [Category.assoc,Category.assoc,post_map,← Category.assoc (Support.overMap _ _ _ _),
    pre_map,Category.assoc]
  exact e

end Fixed
end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network.DiagramComparison.Transfer

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec DiagramComparison.Transfer Filtration UnitDescent FilteredTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem normalized_joint_lifts (B : BU) (F : BottSystem B) (M : Realization B)
    (w : M.Invariance) [Preadditive H] : ∃ z : JointFamily M F w, NormalizedFamily z := by
  obtain ⟨S⟩ := Joint.Normalized.selection_exists
  refine ⟨⟨fun i hi P => Fixed.value M F w S P i hi,
    fun i hi P => Fixed.lift M F w S P i hi,?_⟩,?_,?_⟩
  · intro i hi U V u
    have h : (Fixed.value M F w S U i hi ≫ M.arrow u - Support.overMap M (construction F M w).exhaustion i u ≫
        Fixed.value M F w S V i hi) ≫ projectTo M F w i V = 0 := by
      rw [← supported_iff]
      obtain ⟨t,ht⟩ := Fixed.horizontal_gap M F w S i hi u
      exact ⟨bd (Support.partCone M (construction F M w).exhaustion U) i ≫ t,by rw [Category.assoc]; exact ht.symm⟩
    rw [Preadditive.sub_comp,Category.assoc,projectTo_natural,Category.assoc,sub_eq_zero] at h
    exact h
  · intro i hi hj P
    exact Fixed.vertical_gap M F w S P i hi hj
  · intro i hi U V u
    exact Fixed.horizontal_gap M F w S i hi u

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
