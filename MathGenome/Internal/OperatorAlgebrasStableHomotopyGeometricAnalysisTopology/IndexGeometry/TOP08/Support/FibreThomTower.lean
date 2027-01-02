import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreThomTower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreStableCone
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThomFamilies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ExactCouple

noncomputable section
open JointGeometry.Spectra.Specs CategoryTheory AdvancedHomologicalAlgebra
namespace IndexGeometry.TOP08.FibreThomTower
open ThomFamily FibreEvaluationSpec FibreCone FibreStableCone P202.Cellular TOP05.Couples
universe u
variable (O : Operations.{u}) (L : Cancellation O)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable (H : StableConeLaws O L) {D E G : Sectioned pt.{u}}
abbrev act (F : Sectioned pt.{u}) (v : MapRel D E ∅) :
    SectionDegree.ab O F D →+ SectionDegree.ab O F E := post O F v

include H in
lemma align_nat (v : MapRel D E ∅) (a b c d : ℕ) (h : SectionDegree.Step a b c d)
    (x : SectionDegree.ab O (src.{u} a) (stage D b).suspend) :
    align O L E a b c d h (act O (src a) (O.liftMap (O.liftMap v b) 1) x) =
      induced O v c d (align O L D a b c d h x) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [align, dite_eq_left]
    exact H.natural (src c) (O.liftMap v b) x
  · simp only [align, dite_eq_right (show a ≠ a+1 by omega)]
    unfold induced act
    rw [one_eq, step_eq O v b]
    rfl

include H in
lemma triangle (v : MapRel D E ∅) (a b c d : ℕ) (h : SectionDegree.Step a b c d) :
    Function.Exact (induced O v a b) (quotient O v a b) ∧
    Function.Exact (quotient O v a b) (connecting O L v a b c d h) ∧
    Function.Exact (connecting O L v a b c d h) (induced O v c d) := by
  obtain ⟨ij,jk,ki⟩ := H.exactness (src a) (O.liftMap v b)
  refine ⟨ij,?_,?_⟩
  · intro x
    change align O L D a b c d h (act O (src a) (boundary (O.liftMap v b)) x) = 0 ↔ _
    rw [map_eq_zero_iff _ (align O L D a b c d h).injective]
    exact jk x
  · intro x
    obtain ⟨y,rfl⟩ := (align O L D a b c d h).surjective x
    rw [← align_nat O L H v a b c d h y, map_eq_zero_iff _ (align O L E a b c d h).injective]
    refine (ki y).trans ?_
    exact exists_congr fun z => (align O L D a b c d h).injective.eq_iff.symm

lemma lift_comp (w : MapRel E G ∅) (v : MapRel D E ∅) (b : ℕ) :
    O.liftMap (comp w v) b = comp (O.liftMap w b) (O.liftMap v b) := by
  induction b with
  | zero => rw [O.start,O.start,O.start]
  | succ b ih =>
    rw [step_eq,step_eq,step_eq,ih]
    apply extLat
    intro t z
    change _ = (up (O.liftMap w b)).map ((up (O.liftMap v b)).map ((stage D b).latitude (t,z)))
    rw [up_lat,up_lat,up_lat]; rfl

include H in
lemma induced_comp (w : MapRel E G ∅) (v : MapRel D E ∅) (a b : ℕ)
    (x : grp O a b D) :
    induced O w a b (induced O v a b x) = induced O (comp w v) a b x := by
  unfold induced
  rw [lift_comp]
  exact H.composition _ _ _ x

include H in
lemma inverse (v : MapRel D E ∅) (w : MapRel E D ∅) (e : comp w v = ident D)
    (a b : ℕ) : Function.LeftInverse (induced O w a b) (induced O v a b) := by
  intro x
  rw [induced_comp O L H,e]
  have hi : O.liftMap (ident D) b = ident (stage D b) := by
    clear x
    induction b with
    | zero => rw [O.start]; rfl
    | succ b ih =>
      rw [step_eq,ih]
      exact extLat (fun s z => up_lat _ s z)
  unfold induced
  rw [hi]
  exact H.identity _ x

open ThomFamilies
variable {X Y : TopCat.{u}} (p : C(Y,X))

include H in
lemma fullStage {S : Set X} (hs : ∀ x, x ∈ S) (a b : ℕ) :
    Function.Bijective (induced O (ptMap (thomIn p S)) a b) := by
  let v := ptMap (Skeletal.sectionOfFull p hs).map
  have right : comp (ptMap (thomIn p S)) v = ident (atPt (space p)) :=
    congrArg ptMap ((functorial.2 (Skeletal.sectionOfFull p hs) (Skeletal.attach p S)).symm.trans
      (functorial.1 p))
  have sq : (Skeletal.sectionOfFull p hs).comp (Skeletal.attach p S) =
      identity (Skeletal.stage p S) := by
    have tot : ((Skeletal.sectionOfFull p hs).comp (Skeletal.attach p S)).total =
        (identity (Skeletal.stage p S)).total := by
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      apply Prod.ext
      · exact Subtype.ext z.property.symm
      · rfl
    have base : ((Skeletal.sectionOfFull p hs).comp (Skeletal.attach p S)).base =
        (identity (Skeletal.stage p S)).base := rfl
    generalize (Skeletal.sectionOfFull p hs).comp (Skeletal.attach p S) = s at tot base ⊢
    generalize identity (Skeletal.stage p S) = u at tot base ⊢
    cases s
    cases u
    congr
  have left : comp v (ptMap (thomIn p S)) = ident (atPt (thomOn p S)) :=
    congrArg ptMap ((functorial.2 (Skeletal.attach p S) (Skeletal.sectionOfFull p hs)).symm.trans
      ((congrArg Square.map sq).trans (functorial.1 (Skeletal.stage p S))))
  exact ⟨(inverse O L H _ _ left a b).injective,(inverse O L H _ _ right a b).surjective⟩

include H in
lemma emptyStage (a b : ℕ) (x : grp O a b (atPt (thomOn p ∅))) : x = 0 := by
  let U := atPt (thomOn p ∅)
  have e : ident U = nil U U ∅ := by
    apply extMap
    intro z
    change z = (thomOn p ∅).point
    induction z using TOP05.Cofiber.coneInd (plusMap (Skeletal.stage p ∅)) with
    | l x =>
      cases x with
      | inl x => exact x.property.elim
      | inr => rfl
    | r t y =>
      cases y with
      | inl y => exact y.val.1.property.elim
      | inr => exact coneCylinder_point _ _
  have es (n : ℕ) : ident (stage U n) = nil (stage U n) (stage U n) ∅ := by
    induction n with
    | zero => exact e
    | succ n ih =>
      apply extLat
      intro t z
      have hz : z = (stage U n).sec ((stage U n).proj z) :=
        congrArg (fun f => MapRel.map f z) ih
      exact (congrArg (fun y => (stage U n).latitude (t,y)) hz).trans (axis _ _ _)
  exact (H.identity (src a) (D := stage U b) x).symm.trans
    ((congrArg (fun f => post O (src a) f x) (es b)).trans (post_nil O (src a) x))

include H in
lemma towerLaws [CWStructure X] (k : ℕ) (d : ℤ)
    (hd : ∀ j ≥ d, ∀ x : X, x ∈ skeleton X j) : Laws (diagram O L p k) d := by
  have tri (r n : ℤ) := triangle O L H (advance p r) _ _ _ _ (shifts k n)
  refine ⟨fun r n => (tri r n).1,fun r n => (tri r n).2.1,fun r n => (tri r n).2.2,?_,?_,?_⟩
  · intro r n x
    let S := skeleton X (-(r+1))
    let T := skeleton X (-r)
    have h : S ⊆ T := by
      intro z hz
      obtain ⟨i,hi,hc⟩ := Set.mem_iUnion₂.mp hz
      exact Set.mem_iUnion₂.mpr ⟨i,hi.trans (by omega),hc⟩
    have e : comp (ptMap (thomIn p T)) (advance p r) = ptMap (thomIn p S) :=
      congrArg ptMap (functorial.2 (Skeletal.changeStage p h) (Skeletal.attach p T)).symm
    exact (induced_comp O L H (ptMap (thomIn p T)) (advance p r) (pos k n) (neg k n) x).trans
      (congrArg (fun v => induced O v (pos k n) (neg k n) x) e)
  · intro r hr n
    exact fullStage O L H p (hd (-r) (by omega)) _ _
  · intro r hr n
    have e : skeleton X (-r) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨i,hi,_⟩ := Set.mem_iUnion₂.mp hz
      omega
    change ∀ x : grp O (pos k n) (neg k n) (atPt (thomOn p (skeleton X (-r)))), x = 0
    rw [e]
    exact emptyStage O L H p _ _

lemma exact_pair {A B C : Ab.{u}} (f : A →+ B) (g : B →+ C) (h : Function.Exact f g) :
    ExactPair (AddCommGrpCat.ofHom f) (AddCommGrpCat.ofHom g) := by
  have z : AddCommGrpCat.ofHom f ≫ AddCommGrpCat.ofHom g = 0 := by
    ext x
    exact (h (f x)).mpr ⟨x,rfl⟩
  exact ⟨z,(ShortComplex.ab_exact_iff_function_exact _).mpr h⟩

variable (T : Diagram.{u}) (d : ℤ) (h : Laws T d)

def couple : Couple.{u} where
  D := T.D
  E := T.E
  i p q n e := by subst q; exact AddCommGrpCat.ofHom (T.i p n)
  j p q n e := by
    have he : p = q := by omega
    subst he; exact AddCommGrpCat.ofHom (T.j p n)
  k p q n m e l := by subst q m; exact AddCommGrpCat.ofHom (T.k p n)
  exact_ij p q a n e l := by
    have ha : p = a := by omega
    subst ha e
    exact exact_pair _ _ (h.ij p n)
  exact_jk p a b n m e l r := by
    have ha : p = a := by omega
    subst ha l r
    exact exact_pair _ _ (h.jk p n)
  exact_ki p q n m e l := by
    subst q m
    exact exact_pair _ _ (h.ki p n)

def target : Target (couple T d h) where
  A := T.total
  f := T.forget
  compat := h.compat
  exhaustive n := ⟨-d,fun r hr => h.full r hr n⟩
  bounded n := ⟨1,fun r hr => h.empty r (by omega) n⟩

theorem construct : result.{u} := by
  intro O L H X Y inst fin p k
  obtain ⟨d,hd,covers⟩ := Skeletal.dimension X
  let T := diagram O L p k
  let h := towerLaws O L H p k d covers
  let C := couple T d h
  let B := target T d h
  obtain ⟨S⟩ := (prove_construction C).2.2
  refine ⟨⟨d,hd,covers,h,C,B,S,?_,fun _ _ => rfl,?_⟩⟩
  · exact ⟨fun _ _ => AddEquiv.refl _,fun _ _ => AddEquiv.refl _,fun _ => AddEquiv.refl _,
      fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  · intro r n
    obtain ⟨le,N,hN⟩ := prove_convergence C S B r n
    exact ⟨le,N,fun t ht => (hN t ht).2⟩

end IndexGeometry.TOP08.FibreThomTower
