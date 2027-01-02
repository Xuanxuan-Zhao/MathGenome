import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SmoothBoundaryOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FlagComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DeckChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeTarget
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TubeTargetAlgebra
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TubeTargetLifts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TubeTargetModels
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy

noncomputable section
namespace IndexGeometry.TOP08.TubeTarget
open TubeTargetSpec PDSpec DeckSpec LocalSpec.Singular
open P202.Cellular P202Specs.Topology P202.Topology.MappingCylinder
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.PrismHomotopy P202.PrismHomotopy
open CategoryTheory HomologicalComplex
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {T : Set Z} {n : ℕ}


theorem coefficients (f : C(X,Y)) (b : Space f) :
    Function.Bijective (inducedAt (retract f) b) := by
  have h : ⇑(P202.Topology.homotopyEquivPi1 (retractEquivalence f) b) =
      ⇑(inducedAt (retract f) b) :=
    funext (P202.Topology.homotopyEquivPi1_apply (retractEquivalence f) b)
  rw [← h]
  exact (P202.Topology.homotopyEquivPi1 (retractEquivalence f) b).bijective

abbrev pair (A : Set X) : Pair := ⟨TopCat.of X,A⟩
abbrev pm {f : C(X,Y)} (h : Set.MapsTo f A B) : pair A ⟶ pair B :=
  ⟨TopCat.ofHom f,h⟩
abbrev absPush (f : C(X,Y)) (j : ℕ) := SmoothPDSpec.push f j
abbrev relPush {f : C(X,Y)} (h : Set.MapsTo f A B) (j : ℕ) :=
  ((relativeMap (chainFunctor ℤ ℤ) (pm h)).f j).hom

lemma proj_push {f : C(X,Y)} (h : Set.MapsTo f A B) (j : ℕ)
    (x : Chains ℤ (TopCat.of X) j) :
    π (TopCat.of Y) B j (absPush f j x) =
      relPush h j (π (TopCat.of X) A j x) := by
  have e := congrArg (fun a => a.f j) (projection_map (chainFunctor ℤ ℤ) (pm h))
  exact ConcreteCategory.congr_hom e.symm x

lemma proj_d (A : Set X) (j : ℕ) (x : Chains ℤ (TopCat.of X) (j+1)) :
    π (TopCat.of X) A j (boundary ℤ ℤ (TopCat.of X) j x) =
      diff (TopCat.of X) A j (π (TopCat.of X) A (j+1) x) :=
  ConcreteCategory.congr_hom ((P202Specs.RelativeSingularChains.projection
    (chainFunctor ℤ ℤ) (pair A)).comm (j+1) j).symm x

lemma push_d {f : C(X,Y)} (h : Set.MapsTo f A B) (j : ℕ)
    (x : Rel (TopCat.of X) A (j+1)) :
    diff (TopCat.of Y) B j (relPush h (j+1) x) =
      relPush h j (diff (TopCat.of X) A j x) :=
  ConcreteCategory.congr_hom ((relativeMap (chainFunctor ℤ ℤ) (pm h)).comm (j+1) j) x

abbrev Cy (A : Set X) (n : ℕ) := cycles (X := TopCat.of X) A n

lemma closed (x : Cy A (n+1)) :
    diff (TopCat.of X) A n (π (TopCat.of X) A (n+1) x.val) = 0 :=
  (proj_d A n x.val).symm.trans x.property

def send {f : C(X,Y)} (h : Set.MapsTo f A B) (x : Cy A (n+1)) : Cy B (n+1) :=
  ⟨absPush f _ x.val, by
    change π (TopCat.of Y) B n (boundary ℤ ℤ _ n _) = 0
    rw [proj_d,proj_push h,push_d,closed,map_zero]⟩

lemma cls_eq (x y : Cy A n) : cls x = cls y ↔
    ∃ u, diff (TopCat.of X) A n u =
      π (TopCat.of X) A n x.val - π (TopCat.of X) A n y.val := by
  rw [cls,cls,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  change (∃ u, diff (TopCat.of X) A n u = π (TopCat.of X) A n (x.val - y.val)) ↔ _
  rw [map_sub]

lemma send_eq {f : C(X,Y)} (h : Set.MapsTo f A B) {x y : Cy A (n+1)}
    (e : cls x = cls y) : cls (send h x) = cls (send h y) := by
  obtain ⟨u,hu⟩ := (cls_eq _ _).mp e
  apply (cls_eq _ _).mpr
  refine ⟨relPush h _ u,?_⟩
  dsimp only [send]
  rw [push_d,hu,map_sub,proj_push h,proj_push h]

lemma abs_comp (f : C(X,Y)) (g : C(Y,Z)) (j : ℕ) (x : Chains ℤ (TopCat.of X) j) :
    absPush (g.comp f) j x = absPush g j (absPush f j x) := by
  have e := congrArg (fun a => a.f j)
    ((chainFunctor ℤ ℤ).map_comp (TopCat.ofHom f) (TopCat.ofHom g))
  exact ConcreteCategory.congr_hom e x

lemma abs_id (j : ℕ) (x : Chains ℤ (TopCat.of X) j) :
    absPush (ContinuousMap.id X) j x = x := by
  have e := congrArg (fun a => a.f j)
    ((chainFunctor ℤ ℤ).map_id (TopCat.of X))
  exact ConcreteCategory.congr_hom e x

lemma abs_d (f : C(X,Y)) (j : ℕ) (x : Chains ℤ (TopCat.of X) (j+1)) :
    boundary ℤ ℤ (TopCat.of Y) j (absPush f _ x) =
      absPush f j (boundary ℤ ℤ (TopCat.of X) j x) :=
  ConcreteCategory.congr_hom ((chainMap ℤ ℤ (TopCat.ofHom f)).comm (j+1) j) x

lemma send_homotopy {f g : C(X,Y)} (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B)
    (H : f.Homotopy g) (h : ∀ t x, x ∈ A → H (t,x) ∈ B) (x : Cy A (n+1)) :
    cls (send hg x) = cls (send hf x) := by
  let P : PairHomotopy (pm hf) (pm hg) := ⟨H,fun t a => h t a.val a.property⟩
  let K := quotientPrism (chainFunctor ℤ ℤ) (chainPrism ℤ ℤ P.homotopy)
    (chainPrism ℤ ℤ (restrictHomotopy P)) (chainPrism_subspace ℤ ℤ P)
  let y := π (TopCat.of X) A (n+1) x.val
  apply (cls_eq _ _).mpr
  refine ⟨(K.hom (n+1) (n+2)).hom y,?_⟩
  dsimp only [send]
  rw [proj_push hg,proj_push hf]
  have e := K.comm (n+1)
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)] at e
  have e' := ConcreteCategory.congr_hom e y
  change relPush hg _ y = (K.hom n (n+1)).hom (diff (TopCat.of X) A n y) +
    diff (TopCat.of Y) B (n+1) ((K.hom (n+1) (n+2)).hom y) + relPush hf _ y at e'
  rw [show diff (TopCat.of X) A n y = 0 from closed x,map_zero,zero_add] at e'
  exact (eq_sub_iff_add_eq.mpr e'.symm)

lemma moved [CWStructure X] [CWStructure Y] (A : Subcomplex X) (B : Subcomplex Y)
    (i : C(X,Y)) (r : C(Y,X)) (hi : Set.MapsTo i A.carrier B.carrier)
    (ri : ∀ x, r (i x) = x) (x : Cy A.carrier (n+1)) :
    Moved A B i r (cls x) (cls (send hi x)) := by
  intro M _ S _ c f g d
  rintro ⟨hf,a,b,ha,hb,hab⟩ hd sd H hH
  have eq : ∀ y, y ∈ S → g y = i (f y) :=
    fun y hy => (H.apply_one y).symm.trans (hH 1 y hy)
  have hg : Set.MapsTo g S B.carrier := fun y hy => by
    rw [eq y hy]
    exact hi (hf hy)
  refine ⟨⟨hg,a,send hg a,ha,?_,rfl⟩,sd,?_⟩
  · have hif : Set.MapsTo (i.comp f) S B.carrier := hi.comp hf
    rw [send_homotopy hif hg H (fun t y hy => by rw [hH t y hy]; exact hi (hf hy))]
    have ab : send hif a = send hi b := by
      apply Subtype.ext
      change absPush (i.comp f) _ a.val = absPush i _ b.val
      rw [abs_comp,show absPush f _ a.val = b.val from hab]
    rw [ab]
    exact send_eq hi hb
  · intro y
    rw [eq y.val y.property,hd,ri]
    exact ⟨rfl,rfl⟩

def boundaryEquiv (i : C(X,Y)) (r : C(Y,X)) (ri : ∀ x, r (i x) = x)
    (hB : B = i '' A) : A ≃ₜ B := by
  have hi : Set.MapsTo i A B := by rw [hB]; exact Set.mapsTo_image _ _
  have hr : Set.MapsTo r B A := by
    rw [hB]
    rintro _ ⟨x,hx,rfl⟩
    rwa [ri]
  refine ⟨⟨fun a => ⟨i a.val,hi a.property⟩,fun b => ⟨r b.val,hr b.property⟩,fun a => Subtype.ext (ri _),?_⟩,
    (i.continuous.comp continuous_subtype_val).subtype_mk _,
    (r.continuous.comp continuous_subtype_val).subtype_mk _⟩
  intro b
  apply Subtype.ext
  change i (r b.val) = b.val
  obtain ⟨x,_,e⟩ := (show b.val ∈ i '' A by rw [← hB]; exact b.property)
  rw [← e,ri]

abbrev inc (A : Set X) : C(A,X) := ⟨Subtype.val,continuous_subtype_val⟩

lemma connecting (i : C(X,Y)) (hi : Set.MapsTo i A B)
    (e : A ≃ₜ B) (he : ∀ a : A, (e a).val = i a.val)
    (x : Cy A (n+1+1)) (u : Absolute (TopCat.of A) (n+1))
    (hu : inducedBoundary (X := TopCat.of X) A (cls x) u) :
    ∃ v : Absolute (TopCat.of B) (n+1),
      inducedBoundary (X := TopCat.of Y) B (cls (send hi x)) v ∧
      degreeOne (X := TopCat.of A) (Y := TopCat.of B)
        (TopCat.ofHom (⟨e,e.continuous⟩ : C(A,B))) u v := by
  obtain ⟨c,b,hc,hb,eq⟩ := hu
  let d : C(A,B) := ⟨e,e.continuous⟩
  have hd : Set.MapsTo d ∅ ∅ := fun _ h => h.elim
  refine ⟨cls (send hd b),⟨send hi c,send hd b,send_eq hi hc,rfl,?_⟩,
    hd,b,send hd b,hb,rfl,rfl⟩
  change boundary ℤ ℤ (TopCat.of Y) (n+1) (absPush i _ c.val) =
    absPush (inc B) _ (absPush d _ b.val)
  change boundary ℤ ℤ (TopCat.of X) (n+1) c.val = absPush (inc A) _ b.val at eq
  have comm : (inc B).comp d = i.comp (inc A) := ContinuousMap.ext he
  rw [abs_d,eq,← abs_comp,← abs_comp,comm]

lemma back_degree (i : C(X,Y)) (r : C(Y,X)) (hi : Set.MapsTo i A B)
    (ri : ∀ x, r (i x) = x) (hB : B = i '' A) (x : Cy A (n+1)) :
    pairDegreeOne (X := TopCat.of Y) (Y := TopCat.of X) (TopCat.ofHom r)
      (cls (send hi x)) (cls x) := by
  refine ⟨?_,send hi x,x,rfl,rfl,?_⟩
  · change Set.MapsTo r B A
    rw [hB]
    rintro _ ⟨a,ha,rfl⟩
    rwa [ri]
  · change absPush r _ (absPush i _ x.val) = x.val
    rw [← abs_comp,show r.comp i = ContinuousMap.id X from ContinuousMap.ext ri,abs_id]

lemma slide_fixed (f : C(X,Y)) :
    ∃ h : (ContinuousMap.id (Space f)).Homotopy ((top f).comp (retract f)),
      ∀ t x, h (t,top f x) = top f x :=
  ⟨slide f,fun _ _ => rfl⟩

namespace Edges
open scoped MonoidAlgebra
open BasedComplex
variable (G : Type) [Group G] (m : ℕ)

open Models.Edges (rank d d_zero exactAt)

def order (p : Bool) : Fin m ≃
    (Σ j : {j : ℤ // j % 2 = (if p then 1 else 0)}, Fin (rank m j.val)) := by
  cases p
  · refine Equiv.ofBijective (fun a => ⟨⟨0,rfl⟩,a⟩) ⟨?_,?_⟩
    · intro a b h
      exact eq_of_heq (Sigma.mk.inj h).2
    · rintro ⟨⟨j,hj⟩,a⟩
      have h := a.isLt
      simp only [rank] at h
      simp at hj
      have : j = 0 := by split at h <;> omega
      subst j
      exact ⟨a,rfl⟩
  · refine Equiv.ofBijective (fun a => ⟨⟨1,rfl⟩,a⟩) ⟨?_,?_⟩
    · intro a b h
      exact eq_of_heq (Sigma.mk.inj h).2
    · rintro ⟨⟨j,hj⟩,a⟩
      have h := a.isLt
      simp only [rank] at h
      simp at hj
      have : j = 1 := by split at h <;> omega
      subst j
      exact ⟨a,rfl⟩

def complex : BasedComplex G :=
  ⟨rank m,⟨0,1,fun j h => ite_eq_right (by omega)⟩,d G m,exactAt G m,fun _ => m,order m⟩

lemma block (x : Fin m → ℤ[G]) :
    (complex G m).blockMap (complex G m).D true x = x := by
  funext a
  change d G m 0 ((complex G m).put true x 1) a = x a
  rw [d_zero]
  change x ((order m true).symm (order m true a)) = x a
  rw [Equiv.symm_apply_apply]

lemma torsion_zero :
    ∃ (L : (complex G m).Split) (P : Presentation L), value L P = 0 := by
  obtain ⟨L⟩ := hasSplit (complex G m)
  obtain ⟨P⟩ := hasPresentation L
  refine ⟨L,P,?_⟩
  have h := adjacentSign L P 0 (fun j hj hk => ite_eq_right (by omega))
  rw [ite_eq_left (show (0 : ℤ) % 2 = 0 by decide)] at h
  obtain ⟨U,hu,hv⟩ := h
  have hb : (complex G m).blockMap (complex G m).D true = LinearMap.id :=
    LinearMap.ext (block G m)
  have eq : U = 1 := by
    apply Units.ext
    rw [hu,hb]
    change (LinearMap.id : (Fin m → ℤ[G]) →ₗ[ℤ[G]] _).toMatrixRight' = 1
    simp
  rw [hv,eq]
  simp [classOf,Wh.ofStable]
end Edges

section Cells
open Set
variable [CWStructure X] [CWStructure Y] (f : C(X,Y)) (hf : IsCellular f)
include hf
def old : @Subcomplex (Space f) _ (Cells.cwStructure f hf) := by
  letI := Cells.cwStructure f hf
  refine { cells := fun n => {c | ∃ d : Cell Y n, c = CellLabel.top d}
           contains_closures := ?_ }
  rintro n _ ⟨d,rfl⟩
  rw [P202.Topology.closureOpenCell]
  rintro _ ⟨z,rfl⟩
  have h : characteristic Y n d z ∈ ⋃ j, ⋃ c : Cell Y j, openCell Y j c := by
    rw [CWStructure.cover]; trivial
  obtain ⟨j,c,hc⟩ := mem_iUnion₂.mp h
  refine mem_iUnion₂.mpr ⟨j,⟨CellLabel.top c,c,rfl⟩,?_⟩
  erw [Cells.openCell_top]
  exact ⟨_,hc,rfl⟩

lemma old_carrier : letI := Cells.cwStructure f hf
    (old f hf).carrier = range (top f) := by
  let := Cells.cwStructure f hf
  ext z
  constructor
  · intro hz
    obtain ⟨j,c,hc⟩ := mem_iUnion₂.mp hz
    obtain ⟨d,hd⟩ := c.property
    rw [hd] at hc
    erw [Cells.openCell_top] at hc
    obtain ⟨y,_,rfl⟩ := hc
    exact mem_range_self _
  · rintro ⟨y,rfl⟩
    have h : y ∈ ⋃ j, ⋃ c : Cell Y j, openCell Y j c := by
      rw [CWStructure.cover]; trivial
    obtain ⟨j,c,hc⟩ := mem_iUnion₂.mp h
    refine mem_iUnion₂.mpr ⟨j,⟨CellLabel.top c,c,rfl⟩,?_⟩
    erw [Cells.openCell_top]
    exact ⟨_,hc,rfl⟩

def vertex : letI := Cells.cwStructure f hf
    Cell X 0 ≃ RelCell (old f hf) 0 := by
  letI := Cells.cwStructure f hf
  refine Equiv.ofBijective (fun c => ⟨CellLabel.bottom c,?_⟩) ⟨?_,?_⟩
  · rintro ⟨_,h⟩
    cases h
  · intro a b h
    exact CellLabel.bottom.inj (congrArg Subtype.val h)
  · rintro ⟨c,h⟩
    change CellLabel X Y 0 at c
    cases c with
    | bottom a => exact ⟨a,rfl⟩
    | top a => exact (h ⟨a,rfl⟩).elim

def edge (hX : ∀ n, 0 < n → IsEmpty (Cell X n)) :
    letI := Cells.cwStructure f hf
    Cell X 0 ≃ RelCell (old f hf) 1 := by
  letI := Cells.cwStructure f hf
  refine Equiv.ofBijective (fun c => ⟨CellLabel.prism c,?_⟩) ⟨?_,?_⟩
  · rintro ⟨_,h⟩
    cases h
  · intro a b h
    exact CellLabel.prism.inj (congrArg Subtype.val h)
  · rintro ⟨c,h⟩
    change CellLabel X Y 1 at c
    cases c with
    | bottom a => exact (hX 1 (by decide)).false a |>.elim
    | top a => exact (h ⟨a,rfl⟩).elim
    | prism a => exact ⟨a,rfl⟩

lemma higher (hX : ∀ n, 0 < n → IsEmpty (Cell X n)) (n : ℕ) :
    letI := Cells.cwStructure f hf
    IsEmpty (RelCell (old f hf) (n+2)) := by
  let := Cells.cwStructure f hf
  constructor
  rintro ⟨c,h⟩
  change CellLabel X Y (n+2) at c
  cases c with
  | bottom a => exact (hX _ (by omega)).false a
  | top a => exact h ⟨a,rfl⟩
  | prism a => exact (hX _ (by omega)).false a
end Cells

section Lifted
open KTheoryFoundations.EquivariantPrismChainsSpec
variable [CWStructure X] [CWStructure Y] (f : C(X,Y)) (hf : IsCellular f)
  (hX : ∀ n, 0 < n → IsEmpty (Cell X n)) {m : ℕ} (b : Fin m ≃ Cell X 0)
include hX b
def numbering (hX : ∀ n, 0 < n → IsEmpty (Cell X n)) (b : Fin m ≃ Cell X 0) : letI := Cells.cwStructure f hf
    ∀ j : ℕ, Fin (Models.Edges.rank m j) ≃ RelCell (old f hf) j := by
  letI := Cells.cwStructure f hf
  intro j
  match j with
  | 0 => exact b.trans (vertex f hf)
  | 1 => exact b.trans (edge f hf hX)
  | j+2 =>
    have hr : Models.Edges.rank m (j+2 : ℕ) = 0 := ite_eq_right (by omega)
    have : IsEmpty (Fin (Models.Edges.rank m (j+2 : ℕ))) :=
      hr.symm ▸ inferInstanceAs (IsEmpty (Fin 0))
    have := higher f hf hX j
    exact Equiv.equivOfIsEmpty _ _

/-- The prism runs from the free vertex toward the old subcomplex.
Reverse its orientation to put the quotient differential in identity form. -/
lemma cancel_of_faces (faces : letI := Cells.cwStructure f hf
    ∀ y : Y, ∃ (ω : ∀ n, DiskOrientation.{0} n) (l : Choices (retract f) y (old f hf))
      (_ : CWStructure (DeckSpec.Space (retract f) y)) (P : Frame (retract f) y (old f hf) ω l),
      ∀ a, P.diff 0 (Finsupp.single (edge f hf hX a) 1) =
        -Finsupp.single (vertex f hf a) 1) :
    letI := Cells.cwStructure f hf
    Cancellation (top f) (retract f) m := by
  let := Cells.cwStructure f hf
  refine ⟨old f hf,old_carrier f hf,fun y => ?_⟩
  obtain ⟨ω,l,cw,P,hP⟩ := faces y
  let := cw
  refine ⟨Edges.complex (Pi1 Y y) m,?_,fun j hj hk => ite_eq_right (by omega),
    ⟨Equiv.refl _,Equiv.refl _,fun a => ?_⟩,Edges.torsion_zero _ _⟩
  · refine ⟨fun j hj => ite_eq_right (by omega),ω,l,cw,P,numbering f hf hX b,
      fun j _ => if j = 1 then -1 else 1,?_⟩
    intro j u v
    cases j with
    | succ j =>
      have hu : u.val < Models.Edges.rank m ((j.succ+1 : ℕ) : ℤ) := u.isLt
      rw [show Models.Edges.rank m ((j.succ+1 : ℕ) : ℤ) = 0 from ite_eq_right (by omega)] at hu
      omega
    | zero =>
      change Models.Edges.d (Pi1 Y y) m 0 (Pi.single u 1) v =
        (↑((1 : ℤˣ)⁻¹) : ℤ) • P.diff 0 (Finsupp.single (edge f hf hX (b u))
          ((↑(-1 : ℤˣ) : ℤ) • (1 : RingOf (Pi1 Y y)))) (vertex f hf (b v))
      simp only [Models.Edges.d_zero,inv_one,Units.val_one,one_smul,
        Units.val_neg,neg_smul,Finsupp.single_neg,map_neg,hP,neg_neg]
      change (Pi.single (M := fun _ : Fin m => RingOf (Pi1 Y y)) u 1) v =
        (Finsupp.single (vertex f hf (b u)) (1 : RingOf (Pi1 Y y))) (vertex f hf (b v))
      by_cases e : v = u
      · subst v; rw [Pi.single_eq_same,Finsupp.single_eq_same]
      · rw [Pi.single_eq_of_ne e,Finsupp.single_eq_of_ne (fun h => e (b.injective ((vertex f hf).injective h)))]
  · exact DFunLike.congr_fun (Models.Edges.d_zero (Pi1 Y y) m) _
end Lifted

section
open DeckChains DeckChains.Sweep CylinderTracks P202.Topology Set
open KTheoryFoundations JointTopology.CellQuotients JointTopology.CellChains
open private liftAlong liftTrack rel from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks

set_option maxHeartbeats 4500000 in
theorem cancellation [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    (f : C(X,Y)) (hf : IsCellular f) (hX : ∀ j, 0 < j → IsEmpty (Cell X j))
    {m : ℕ} (b : Fin m ≃ Cell X 0) :
    letI := Cells.cwStructure f hf
    Cancellation (top f) (retract f) m := by
  let := Cells.cwStructure f hf
  apply cancel_of_faces f hf hX b
  intro y
  have hp := ((IndexGeometry.TOP08.Covering.cw Y).2.2.2 y).2.1.1
  let A := emptySubcomplex X
  have ha : A.carrier = ∅ := emptySubcomplex_carrier
  let l : Choices f y A := fun j a => Classical.choice
    ((DeckChains.coordinates f y hp A j).1 a)
  let q := retract f
  let s : Choices q y (old f hf) := by
    rintro n ⟨c,h⟩
    change CellLabel X Y n at c
    cases c with
    | bottom d =>
      exact liftAlong q (CellLabel.bottom d) (l _ (rel ha d)) (ContinuousMap.id _) (fun _ => rfl)
    | top d => exact (h ⟨d,rfl⟩).elim
    | @prism j d =>
      let e := DiskCylinder.parametrization j
      exact liftAlong q (CellLabel.prism d) (l _ (rel ha d))
        ⟨fun z => (e z).1,continuous_fst.comp e.continuous⟩ (fun _ => rfl)
  obtain ⟨W,hW⟩ := frames f y hp
  obtain ⟨V,hV⟩ := frames q y hp
  let := W
  let := V
  obtain ⟨P⟩ := hW A Sweep.ω l
  obtain ⟨Q⟩ := hV (old f hf) Sweep.ω s
  refine ⟨Sweep.ω,s,V,Q,?_⟩
  let T := liftTrack P Q ha ((cylinder f).comp ⟨Prod.swap,continuous_swap⟩)
    (fun _ _ => rfl) (by
      intro e n x hx
      cases e
      · exact Cells.bottom_skeletonLT f hx
      · change cylinder f (x,1) ∈ skeletonLT _ n
        rw [cylinder_one]
        exact Cells.top_skeletonLT f (Cells.cellular_skeletonLT f hf hx))
    (fun _ t _ hx => Cells.cylinder_skeletonLT f hf hx t)
  have ht : ∀ z, (T.ends true).map z ∈ Q.B.carrier := by
    intro z
    rw [Q.carrier,old_carrier]
    exact ⟨f z.val.1,(cylinder_one f z.val.1).symm⟩
  intro a
  let c := rel ha a
  let u := vertex f hf a
  let v := edge f hf hX a
  let j := P.idx 0 ⟨c,l 0 c⟩
  let j₀ := Q.idx 0 ⟨u,s 0 u⟩
  let j₁ := Q.idx 1 ⟨v,s 1 v⟩
  let z := diskClass P.B 0 j (Sweep.ω 0)
  have he : prism T 0 z = diskClass Q.B 1 j₁ (Sweep.ω 1) := by
    apply disk_push T 0 j j₁ _ (Sweep.ω 0) (nextOrient 0 (Sweep.ω 0))
      (EquivariantPrismChains.prismOrientation 0 (Sweep.ω 0)).choose_spec
    intro w
    dsimp only [j,j₁]
    rw [P.chart,Q.chart]
    apply Subtype.ext
    let p := DiskCylinder.parametrization 0 w
    exact Prod.ext (congrArg (fun x => cylinder f (x,p.2)) ((l 0 c).property p.1)) rfl
  have hb : endMap T false 0 z = diskClass Q.B 0 j₀ (Sweep.ω 0) := by
    apply push_disk _ _ _ _ j j₀
    intro w
    dsimp only [j,j₀]
    rw [P.chart,Q.chart]
    exact Subtype.ext (Prod.ext (congrArg (bottom f) ((l 0 c).property w)) rfl)
  have hz : endMap T true 0 z = 0 := by
    let F := onLayer P.B Q.B (T.ends true) (T.stable true) 0
    have eq := P202.Homology.CellularDegrees.relativeMap_zero_of_range_in_subspace F
      (fun a => Or.inl (ht a.val)) (ordinaryFunctor ℤ ℤ)
    change HomologicalComplex.homologyMap (relativeMap (ordinaryFunctor ℤ ℤ) F) (0 : ℤ) z = _
    rw [eq,HomologicalComplex.homologyMap_zero]
    rfl
  have hd := prism_delta_zero T z
  rw [hz,hb,zero_sub] at hd
  have hg : Q.coord 1 (prism T 0 z) = Finsupp.single v 1 :=
    (congrArg (Q.coord 1) he).trans (Q.gen 1 v)
  rw [← hg,Q.boundary_eq,hd,map_neg]
  exact congrArg Neg.neg (Q.gen 0 u)
end

section Boundary
open Set KTheoryFoundations.RelativeObstructionStages
variable [CWStructure X] [CWStructure Y] (f : C(X,Y)) (hf : IsCellular f)
local notation "Cyl" => Space f

/-- The boundary identification preserves every characteristic disk,
even if the subcomplex was supplied only by a carrier equation. -/
theorem boundary_cells (A : Subcomplex Y) :
    letI := Cells.cwStructure f hf
    ∀ B : Subcomplex Cyl, B.carrier = top f '' A.carrier →
    letI := subcomplexCWStructure A
    letI := subcomplexCWStructure B
    ∀ n, ∃ e : Cell A n ≃ Cell B n, ∀ a w,
      (characteristic B n (e a) w).val = top f (characteristic A n a w).val := by
  let := Cells.cwStructure f hf
  intro B h
  let := subcomplexCWStructure A
  let := subcomplexCWStructure B
  intro n
  have mem := Models.cellMembership f hf A B h n
  let t : A.cells n → B.cells n := fun a =>
    ⟨CellLabel.top a.val,(mem _).mpr ⟨_,a.property,rfl⟩⟩
  refine ⟨Equiv.ofBijective t ⟨?_,?_⟩,?_⟩
  · exact fun _ _ e => Subtype.ext (CellLabel.top.inj (congrArg Subtype.val e))
  · rintro ⟨c,hc⟩
    obtain ⟨a,ha,rfl⟩ := (mem c).mp hc
    exact ⟨⟨a,ha⟩,rfl⟩
  · intro a w
    cases n <;> rfl

theorem relative_zero [ConnectedSpace Y] (hX : ∀ j, 0 < j → IsEmpty (Cell X j))
    {m : ℕ} (b : Fin m ≃ Cell X 0) :
    letI := Cells.cwStructure f hf
    ∃ T : Subcomplex Cyl, T.carrier = range (top f) ∧
      ∀ y, SimpleSpec.relative T (retract f) y 0 := by
  obtain ⟨T,hT,H⟩ := cancellation f hf hX b
  refine ⟨T,hT,fun y => ?_⟩
  obtain ⟨D,hD,_,_,v⟩ := H y
  exact ⟨D,hD,v⟩
end Boundary

/-- Transport of classes independently of the duality tests. This uses
the given boundary orientation to choose a compatible pair of cycles. -/
theorem classes [CWStructure X] [CWStructure Y] (A : Subcomplex X) (B : Subcomplex Y)
    (i : C(X,Y)) (r : C(Y,X)) (ri : ∀ x, r (i x) = x)
    (hB : B.carrier = i '' A.carrier)
    (z : Hrel A.carrier (n+1+1))
    (hz : boundaryOrientation.{0,0} (X := TopCat.of X) A.carrier _ z) :
    ∃ (e : A ≃ₜ B) (w : Hrel B.carrier (n+1+1)),
      (∀ a : A, (e a).val = i a.val) ∧
      pairDegreeOne (X := TopCat.of X) (Y := TopCat.of Y) (TopCat.ofHom i) z w ∧
      pairDegreeOne (X := TopCat.of Y) (Y := TopCat.of X) (TopCat.ofHom r) w z ∧
      (∃ (u : Absolute (TopCat.of A) (n+1)) (v : Absolute (TopCat.of B) (n+1)),
        inducedBoundary (X := TopCat.of X) A.carrier z u ∧
        inducedBoundary (X := TopCat.of Y) B.carrier w v ∧
        degreeOne (X := TopCat.of A) (Y := TopCat.of B)
          (TopCat.ofHom (⟨e,e.continuous⟩ : C(A,B))) u v ∧
        orientedSpace.{0,0} (TopCat.of A) _ u) ∧ Moved A B i r z w := by
  obtain ⟨u,hu,ho⟩ := hz
  obtain ⟨x,_,hx,_,_⟩ := id hu
  subst z
  have hi : Set.MapsTo i A.carrier B.carrier := by rw [hB]; exact Set.mapsTo_image _ _
  let e := boundaryEquiv i r ri hB
  have he : ∀ a : A, (e a).val = i a.val := fun _ => rfl
  obtain ⟨v,hv,hd⟩ := connecting i hi e he x u hu
  exact ⟨e,cls (send hi x),he,⟨hi,x,send hi x,rfl,rfl,rfl⟩,
    back_degree i r hi ri hB x,⟨u,v,hu,hv,hd,ho⟩,moved A B i r hi ri x⟩

end IndexGeometry.TOP08.TubeTarget

namespace IndexGeometry.TOP08.TubeTarget
open SimpleMaps
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section Algebra
variable {G : Type} [Group G] {C D : Chains G} {m : ℕ}

/-- The top cells split off degreewise. In the quotient the top
endpoint of each prism disappears, leaving minus its free endpoint. -/
theorem splitRetraction (ext : TubeSpec.extensionTorsion)
    (i : Map D C) (r : Map C D)
    (σ : ∀ j, (Fin (D.r j) ⊕ Fin (Models.Edges.rank m j)) ≃ Fin (C.r j))
    (hi : ∀ j a, i.app j (Pi.single a 1) = Pi.single (σ j (.inl a)) 1)
    (hr : ∀ j a, r.app j (Pi.single (σ j (.inl a)) 1) = Pi.single a 1)
    (hd : ∀ a : Fin m, ∃ x, C.d 0 (Pi.single (σ 1 (.inr a)) 1) =
        i.app 0 x - Pi.single (σ 0 (.inr a)) 1) : torsion r 0 := by
  have hin : torsion i 0 := by
    refine Models.simpleInclusion ext i (-1) (.inr rfl) σ hi ?_
    intro a
    obtain ⟨x,hx⟩ := hd a
    exact ⟨x,by rw [hx,neg_smul,one_smul,sub_eq_add_neg]⟩
  have ri (j : ℤ) (x : D.V j) : r.app j (i.app j x) = x := by
    apply Models.byBasis (r.app j ∘ₗ i.app j) LinearMap.id _ x
    intro a
    rw [LinearMap.comp_apply,hi,hr]
    rfl
  -- Postcompose the homotopy from i g to the identity with the retraction.
  obtain ⟨g,hgi,hig⟩ := (torsionExistsIff i).mp ⟨0,hin⟩
  have hg := chainInverseProof i g hgi hig hin
  refine (chainHomotopyProof g r ?_ 0).mp hg
  obtain ⟨H,hH⟩ := hig
  refine ⟨fun j => r.app (j+1) ∘ₗ H j,fun j x => ?_⟩
  have h := congrArg (r.app (j+1)) (hH j x)
  simp only [identity,comp,LinearMap.comp_apply,LinearMap.id_apply,map_add,ri,← r.comm] at h
  exact h
end Algebra

open P202.Topology.MappingCylinder P202.Topology P202.Cellular P202Specs.Topology
open JointTopology.Homotopy DeckSpec GeometryRows DeckChains
open KTheoryFoundations.EquivariantPrismChainsSpec
open CylinderTracks Set
open private liftAlong from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks
open private liftMap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks

section CellMaps
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CWStructure X] [CWStructure Y] {p : C(X,Z)} {q : C(Y,Z)} {b : Z}
  {A : Subcomplex X} {B : Subcomplex Y} {ω : ∀ j, DiskOrientation.{0} j}
  {l : Choices p b A} {s : Choices q b B}
  [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
  {P : Frame p b A ω l} {Q : Frame q b B ω s}
  {U V : Chains (Pi1 Z b)}

def idx (e : Enumeration P U) {n : ℕ} (a : RelCell A n) :=
  (e.index n).symm a

def vec (e : Enumeration P U) {n : ℕ} (a : RelCell A n) : U.V n :=
  Pi.single (idx e a) 1

lemma read_vec (e : Enumeration P U) {n : ℕ} (a : RelCell A n) :
    readRows (b := b) (e.index n) (Finsupp.single a 1) = vec e a := by
  obtain ⟨j,rfl⟩ := (e.index n).surjective a
  rw [readRows_single,vec,idx,Equiv.symm_apply_apply]

/-- Realize a cellular map and compute any column where the lift takes
the chosen characteristic disk to a chosen disk with unchanged parameters. -/
theorem cellMap (e : Enumeration P U) (d : Enumeration Q V)
    (f : C(X,Y)) (hp : ∀ x, q (f x) = p x) (hf : IsCellular f) (ha : A.carrier = ∅) :
    ∃ (a : Map U V) (rows : ∀ j, Rows b A j →ₗ[ℤ[Pi1 Z b]] Rows b B j),
      inducedRows P Q f rows ∧
      (∀ (n : ℕ) i j, a.app n (Pi.single i 1) j =
        rows n (Finsupp.single (e.index n i) 1) (d.index n j)) ∧
      ∀ (n : ℕ) (u : RelCell A n) (v : RelCell B n),
        (∀ w, ((s n v).val w).val = (f (((l n u).val w).val.1),((l n u).val w).val.2)) →
          a.app n (vec e u) = vec d v := by
  let F := liftMap P Q f hp (fun _ _ hx => Cells.cellular_skeletonLT f hf hx)
  have hF : MapsTo F.map P.B.carrier Q.B.carrier := by
    rw [P.carrier,ha,preimage_empty]
    exact mapsTo_empty _ _
  obtain ⟨m,hm,hm'⟩ := DeckChains.Assembly.map_rows P Q f F hF (fun _ => rfl)
  obtain ⟨a,ha'⟩ := enumerateMap e d m hm.2
  refine ⟨a,m,hm,ha',?_⟩
  intro n u v he
  have h : m n (Finsupp.single u 1) = Finsupp.single v 1 := by
    rw [← P.gen n u,hm']
    refine (congrArg (Q.coord n) (push_disk P.B Q.B F hF (P.idx n ⟨u,l n u⟩)
      (Q.idx n ⟨v,s n v⟩) ?_ (ω n))).trans (Q.gen n v)
    intro w
    rw [P.chart,Q.chart]
    exact Subtype.ext (he w).symm
  rw [← read_vec,enumApp e d m a ha',h,read_vec]

lemma mapsCell (f : C(X,Y)) (t : ∀ j, Cell X j → Cell Y j)
    (ht : ∀ j a z, f (characteristic X j a z) = characteristic Y j (t j a) z) :
    IsCellular f := by
  intro n x hx
  obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨a,w,rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion₂.mpr ⟨j,hj,mem_iUnion.mpr ⟨t j a,w,(ht j a _).symm⟩⟩

end CellMaps

section Components
open KTheoryFoundations.RelativeObstructionStages
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y]

def whole (X : Type) [TopologicalSpace X] [CWStructure X] : Subcomplex X where
  cells _ := univ
  contains_closures := by
    intro n c h x _
    have : x ∈ ⋃ j, ⋃ a : Cell X j, openCell X j a := by rw [CWStructure.cover]; trivial
    obtain ⟨j,a,ha⟩ := mem_iUnion₂.mp this
    exact mem_iUnion₂.mpr ⟨j,⟨a,trivial⟩,ha⟩

lemma whole_carrier : (whole X).carrier = univ := by
  apply eq_univ_of_forall
  intro x
  have : x ∈ ⋃ j, ⋃ a : Cell X j, openCell X j a := by rw [CWStructure.cover]; trivial
  obtain ⟨j,a,ha⟩ := mem_iUnion₂.mp this
  exact mem_iUnion₂.mpr ⟨j,⟨a,trivial⟩,ha⟩

def forget (X : Type) [TopologicalSpace X] [CWStructure X] : (whole X) ≃ₜ X where
  toFun := Subtype.val
  invFun x := ⟨x,by rw [whole_carrier]; trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

def unlabel (X : Type) [TopologicalSpace X] [CWStructure X] (n : ℕ) :
    letI := subcomplexCWStructure (whole X)
    Cell (whole X) n ≃ Cell X n :=
  ⟨Subtype.val,fun c => ⟨c,trivial⟩,fun _ => rfl,fun _ => rfl⟩

/-- A homeomorphism preserving the parametrized disks has monomial
matrices in lifted bases. This also applies to a single boundary component. -/
theorem disk_equiv_zero [ConnectedSpace X] [Finite (Σ n, Cell X n)]
    (u : X ≃ₜ Y) (σ : ∀ n, Cell X n ≃ Cell Y n)
    (hu : ∀ n a w, u (characteristic X n a w) = characteristic Y n (σ n a) w)
    (b : Y) : SimpleSpec.torsion u.toHomotopyEquiv.toFun b 0 := by
  have : Finite (Σ n, Cell Y n) := Finite.of_equiv _ (Equiv.sigmaCongrRight σ)
  have : ConnectedSpace Y := u.connectedSpace_iff.mp inferInstance
  let f := u.toHomotopyEquiv
  have hf : IsCellular f.toFun :=
    mapsCell f.toFun (fun j => σ j) hu
  have hp := ((IndexGeometry.TOP08.Covering.cw Y).2.2.2 b).2.1.1
  let A := emptySubcomplex X
  let B := emptySubcomplex Y
  have ha : A.carrier = ∅ := emptySubcomplex_carrier
  have hb : B.carrier = ∅ := emptySubcomplex_carrier
  let t := fun j => (DeckChains.Assembly.absCell ha j).trans
    ((σ j).trans (DeckChains.Assembly.absCell hb j).symm)
  obtain ⟨W,k,⟨Q⟩⟩ := frameExists (ContinuousMap.id Y) b B hp Sweep.ω
  let l : Choices f.toFun b A := fun j c =>
    liftAlong f.toFun c.val (k j (t j c)) (ContinuousMap.id _) (hu j c.val)
  obtain ⟨V,hV⟩ := frames f.toFun b hp
  obtain ⟨P⟩ := hV A Sweep.ω l
  obtain ⟨C,⟨e⟩⟩ := enumerate P
  obtain ⟨D,⟨d⟩⟩ := enumerate Q
  obtain ⟨a,m,hm,ha',h⟩ := cellMap e d f.toFun (fun _ => rfl) hf ha
  have hl : lifted f.toFun b a := ⟨A,B,ha,hb,Sweep.ω,l,k,V,W,P,Q,e,d,m,hm,ha'⟩
  apply (((cylinderProof f hf b).2 a hl).2 0).2.mp
  let perm : ∀ j, Fin (C.r j) ≃ Fin (D.r j)
    | .ofNat n => (e.index n).trans ((t n).trans (d.index n).symm)
    | .negSucc n => finCongr ((e.negative _ (by omega)).trans (d.negative _ (by omega)).symm)
  apply Transport.monoTorsion a perm (fun _ _ => (1,1))
  rintro (n|n) j
  · have eq := h n (e.index n j) (t n (e.index n j)) (fun w =>
      Prod.ext (((k n (t n (e.index n j))).property w).trans
        (hu n (e.index n j).val w).symm) rfl)
    simp only [vec,idx,Equiv.symm_apply_apply] at eq
    rw [show Transport.unit ((1,1) : Transport.Weight (Pi1 Y b)) = 1 by
      simp [Transport.unit,MonoidAlgebra.one_def],one_smul]
    exact eq
  · have := j.isLt
    have := e.negative (.negSucc n) (by omega)
    omega

theorem forget_zero [ConnectedSpace X] [Finite (Σ n, Cell X n)] (b : X) :
    letI := subcomplexCWStructure (whole X)
    SimpleSpec.torsion (forget X).toHomotopyEquiv.toFun b 0 := by
  let := subcomplexCWStructure (whole X)
  have : Finite (Σ n, Cell (whole X) n) :=
    Finite.of_equiv _ (Equiv.sigmaCongrRight (unlabel X)).symm
  have : ConnectedSpace (whole X) := (forget X).connectedSpace_iff.mpr inferInstance
  exact disk_equiv_zero (forget X) (unlabel X) (fun _ _ _ => rfl) b

/-- Change the target of a simple map by a disk-preserving homeomorphism.
For a disconnected target, compose the lifted maps on each component. -/
theorem simple_after_relabel {Z : Type} [TopologicalSpace Z] [CWStructure Z]
    (u : X ≃ₜ Y) (σ : ∀ n, Cell X n ≃ Cell Y n)
    (hu : ∀ n a w, u (characteristic X n a w) = characteristic Y n (σ n a) w)
    (d : C(Z,X)) (hd : SimpleSpec.simple d) :
    SimpleSpec.simple (u.toHomotopyEquiv.toFun.comp d) := by
  obtain ⟨fz,fx,⟨w,rfl⟩,hs⟩ := hd
  have fy : Finite (Σ n, Cell Y n) := Finite.of_equiv _ (Equiv.sigmaCongrRight σ)
  refine ⟨fz,fy,⟨w.trans u.toHomotopyEquiv,rfl⟩,fun y => ?_⟩
  obtain ⟨L,A,hA,hL,g,a,hg,ht⟩ := hs (u.symm y)
  obtain ⟨B,hB⟩ : ∃ B : Subcomplex Y, B.carrier = connectedComponent y := by
    apply Subdivision.carrierOfCells _ isClosed_connectedComponent
    rintro n j ⟨x,hx,hy⟩
    rw [connectedComponent_eq hy]
    exact (isPreconnected_iff_preconnectedSpace.mpr
      (Subdivision.openCellConnected (X := Y) n j)).subset_connectedComponent hx
  have ha : A.carrier = u ⁻¹' B.carrier := by
    rw [hA,hB]
    ext x
    rw [mem_preimage]
    constructor
    · intro h
      simpa only [u.apply_symm_apply] using u.continuous.mapsTo_connectedComponent (u.symm y) h
    · intro h
      simpa only [u.symm_apply_apply] using u.symm.continuous.mapsTo_connectedComponent y h
  let := subcomplexCWStructure L
  let := subcomplexCWStructure A
  let := subcomplexCWStructure B
  let v : A ≃ₜ B := u.sets ha
  have : ConnectedSpace A := ht.2.2.2.1
  have : Finite (Σ n, Cell A n) := ht.2.1
  have mem (n : ℕ) (j : Cell X n) : j ∈ A.cells n ↔ σ n j ∈ B.cells n := by
    let z : OpenDisk n := ⟨0,by simp⟩
    rw [cell_mem A _ z,cell_mem B _ z,ha,mem_preimage]
    exact iff_of_eq (congrArg (· ∈ B.carrier) (hu n j (interiorInclusion n z)))
  let t : ∀ n, Cell A n ≃ Cell B n := fun n => (σ n).subtypeEquiv (mem n)
  have hv (n : ℕ) (j : Cell A n) (z : Disk n) :
      v (characteristic A n j z) = characteristic B n (t n j) z :=
    Subtype.ext (hu n j.val z)
  have h := compositionProof g v.toHomotopyEquiv.toFun a 0 0 ht (disk_equiv_zero v t hv (v a))
  rw [map_zero,add_zero] at h
  exact ⟨L,B,hB,by rw [hL,ha]; rfl,_,_,fun x => congrArg u (hg x),h⟩

/-- The old-coordinate equality from `Moved` gives a simple restriction
also in the subcomplex CW structure of the expanded target. -/
theorem moved_boundary_simple (f : C(X,Y)) (hf : IsCellular f) (A : Subcomplex Y) :
    letI := Cells.cwStructure f hf
    ∀ B : Subcomplex (Space f), B.carrier = top f '' A.carrier →
    letI := subcomplexCWStructure A
    letI := subcomplexCWStructure B
    ∀ {M : Type} [TopologicalSpace M] (S : Set M) [CWStructure S]
      (d : C(S,A)) (g : C(M,Space f)), SimpleSpec.simple d →
      (∀ x : S, g x.val = top f (d x).val) →
      ∃ d' : C(S,B), SimpleSpec.simple d' ∧ ∀ x : S, (d' x).val = g x.val := by
  let := Cells.cwStructure f hf
  intro B hB
  let := subcomplexCWStructure A
  let := subcomplexCWStructure B
  intro M _ S _ d g hd hg
  let u : A ≃ₜ B := boundaryEquiv (top f) (retract f) (retract_top f) hB
  choose σ hσ using boundary_cells f hf A B hB
  have hu (n : ℕ) (a : Cell A n) (z : Disk n) :
      u (characteristic A n a z) = characteristic B n (σ n a) z :=
    Subtype.ext (hσ n a z).symm
  exact ⟨_,simple_after_relabel u σ hu d hd,fun x => (hg x).symm⟩
end Components

section Connected
open KTheoryFoundations.RelativeObstructionStages
theorem connected_simple {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
    [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)]
    (f : ContinuousMap.HomotopyEquiv X Y) (b : X)
    (h : SimpleSpec.torsion f.toFun (f b) 0) : SimpleSpec.simple f.toFun := by
  refine ⟨inferInstance,inferInstance,⟨f,rfl⟩,fun y =>
    ⟨whole X,whole Y,by rw [whole_carrier,PreconnectedSpace.connectedComponent_eq_univ],
      by rw [whole_carrier,whole_carrier,preimage_univ],?_⟩⟩
  let := subcomplexCWStructure (whole X)
  let := subcomplexCWStructure (whole Y)
  have t := compositionProof _ _ _ _ _ (forget_zero b) h
  rw [map_zero,add_zero] at t
  have s := inverseOnComponent existenceProof compositionProof
    (forget Y).toHomotopyEquiv (f b) (forget_zero (f b))
  have u := compositionProof _ _ _ _ _ t s
  rw [map_zero,add_zero] at u
  exact ⟨_,_,fun _ => rfl,u⟩
end Connected

section Cylinder
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] (f : C(X,Y)) (hf : IsCellular f)

omit [CWStructure X] [CWStructure Y] in
theorem cylinderConnected [ConnectedSpace Y] : ConnectedSpace (Space f) := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  refine connectedSpace_iff_connectedComponent.mpr ⟨top f y,eq_univ_of_forall fun z => ?_⟩
  have ht : top f (retract f z) ∈ connectedComponent (top f y) :=
    (top f).continuous.mapsTo_connectedComponent y (by simp)
  rw [connectedComponent_eq ht]
  let p : C(unitInterval,Space f) := ⟨fun t => slide f (t,z),by fun_prop⟩
  have h := p.continuous.mapsTo_connectedComponent 1
    (show (0 : unitInterval) ∈ connectedComponent (1 : unitInterval) by simp)
  have ez : p 0 = z := (slide f).apply_zero z
  have eo : p 1 = top f (retract f z) := (slide f).apply_one z
  rw [eo,ez] at h
  exact h

include hf
def topLabels (n : ℕ) :
    letI := Cells.cwStructure f hf
    Cell Y n ≃ (old f hf).cells n := by
  letI := Cells.cwStructure f hf
  refine Equiv.ofBijective (fun a => ⟨CellLabel.top a,a,rfl⟩) ⟨?_,?_⟩
  · exact fun _ _ h => CellLabel.top.inj (congrArg Subtype.val h)
  · rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩

def allLabels (hX : ∀ j, 0 < j → IsEmpty (Cell X j)) {m : ℕ} (b : Fin m ≃ Cell X 0)
    (n : ℕ) :
    letI := Cells.cwStructure f hf
    Cell Y n ⊕ Fin (Models.Edges.rank m n) ≃ Cell (Space f) n := by
  classical
  letI := Cells.cwStructure f hf
  exact ((topLabels f hf n).sumCongr (numbering f hf hX b n)).trans
    (Equiv.sumCompl (fun a => a ∈ (old f hf).cells n))
end Cylinder

section Enumerated
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CWStructure X] [CWStructure Y] {p : C(X,Z)} {q : C(Y,Z)} {b : Z}
  {A : Subcomplex X} {B : Subcomplex Y} {ω : ∀ j, DiskOrientation.{0} j}
  {l : Choices p b A} {s : Choices q b B}
  [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
  {P : Frame p b A ω l} {Q : Frame q b B ω s}
  {U V : Chains (Pi1 Z b)}

lemma splitCells (ext : TubeSpec.extensionTorsion) (e : Enumeration P U) (d : Enumeration Q V)
    (i : Map U V) (r : Map V U) {m : ℕ}
    (t : ∀ n : ℕ, RelCell A n ⊕ Fin (Models.Edges.rank m n) ≃ RelCell B n)
    (hi : ∀ n u, i.app (n : ℕ) (vec e u) = vec d (t n (.inl u)))
    (hr : ∀ n u, r.app (n : ℕ) (vec d (t n (.inl u))) = vec e u)
    (hd : ∀ a : Fin m, ∃ x, V.d 0 (vec d (t 1 (.inr a))) =
        i.app 0 x - vec d (t 0 (.inr a))) : torsion r 0 := by
  let σ : ∀ j, Fin (U.r j) ⊕ Fin (Models.Edges.rank m j) ≃ Fin (V.r j)
    | .ofNat n => ((e.index n).sumCongr (Equiv.refl _)).trans ((t n).trans (d.index n).symm)
    | .negSucc n => finSumFinEquiv.trans (finCongr (by
        rw [e.negative _ (by omega),d.negative _ (by omega)]
        simp [Models.Edges.rank]))
  apply splitRetraction ext i r σ _ _ hd
  · rintro (n|n) j
    · have h := hi n (e.index n j)
      rw [show vec e (e.index n j) = Pi.single j 1 by
        unfold vec idx; rw [Equiv.symm_apply_apply]] at h
      exact h
    · have := j.isLt
      have := e.negative (.negSucc n) (by omega)
      omega
  · rintro (n|n) j
    · have h := hr n (e.index n j)
      rw [show vec e (e.index n j) = Pi.single j 1 by
        unfold vec idx; rw [Equiv.symm_apply_apply]] at h
      exact h
    · have := j.isLt
      have := e.negative (.negSucc n) (by omega)
      omega

open JointTopology.CellComparison JointTopology.CellChains

lemma read_layer (e : Enumeration P U) (d : Enumeration Q V)
    (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
    (h : MapsTo F.map P.B.carrier Q.B.carrier)
    (a : Map U V) (rows : ∀ n, Rows b A n →ₗ[ℤ[Pi1 Z b]] Rows b B n)
    (he : ∀ (n : ℕ) i j, a.app n (Pi.single i 1) j =
        rows n (Finsupp.single (e.index n i) 1) (d.index n j))
    (hr : ∀ n x, rows n (P.coord n x) = Q.coord n (layerPush P.B Q.B F h n x))
    (n : ℕ) (z : group P.B ℤ ℤ n) :
    a.app n (readRows (e.index n) (P.coord n z)) =
      readRows (d.index n) (Q.coord n (layerPush P.B Q.B F h n z)) := by
  rw [enumApp e d rows a he,hr]
end Enumerated

section Whiskers
open JointTopology.CellComparison JointTopology.CellChains
open KTheoryFoundations Sweep
open private liftTrack rel from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] [ConnectedSpace Y] [Finite (Σ n, Cell Y n)]
  (f : C(X,Y)) (hf : IsCellular f) (hX : ∀ n, 0 < n → IsEmpty (Cell X n))
  {m : ℕ} (b : Fin m ≃ Cell X 0)
include hX b

set_option maxHeartbeats 6500000 in
theorem collapse_zero (ext : TubeSpec.extensionTorsion) (y : Y) :
    letI := Cells.cwStructure f hf
    Finite (Σ n, Cell (Space f) n) → SimpleSpec.torsion (retract f) y 0 := by
  let := Cells.cwStructure f hf
  intro fin
  have := cylinderConnected f
  have hp := ((IndexGeometry.TOP08.Covering.cw Y).2.2.2 y).2.1.1
  let A := emptySubcomplex X
  let B := emptySubcomplex Y
  let E := emptySubcomplex (Space f)
  have ha : A.carrier = ∅ := emptySubcomplex_carrier
  have hb : B.carrier = ∅ := emptySubcomplex_carrier
  have hc : E.carrier = ∅ := emptySubcomplex_carrier
  obtain ⟨W,l,⟨P⟩⟩ := frameExists f y A hp Sweep.ω
  obtain ⟨V,k,⟨R⟩⟩ := frameExists (ContinuousMap.id Y) y B hp Sweep.ω
  let s : Choices (retract f) y E := by
    rintro n ⟨c,_⟩
    change CellLabel X Y n at c
    cases c with
    | bottom d =>
      exact liftAlong (retract f) (CellLabel.bottom d) (l _ (rel ha d)) (ContinuousMap.id _) (fun _ => rfl)
    | top d =>
      exact liftAlong (retract f) (CellLabel.top d) (k _ (rel hb d)) (ContinuousMap.id _) (fun _ => rfl)
    | @prism j d =>
      let e := DiskCylinder.parametrization j
      exact liftAlong (retract f) (CellLabel.prism d) (l _ (rel ha d))
        ⟨fun z => (e z).1,continuous_fst.comp e.continuous⟩ (fun _ => rfl)
  obtain ⟨L,hL⟩ := frames (retract f) y hp
  obtain ⟨Q⟩ := hL E Sweep.ω s
  obtain ⟨C,⟨d⟩⟩ := enumerate Q
  obtain ⟨D,⟨e⟩⟩ := enumerate R
  have hr := Models.collapseCellular f hf
  obtain ⟨r,rows,hm,entries,onTop⟩ := cellMap d e (retract f) (fun _ => rfl) hr hc
  have hl : lifted (retract f) y r := ⟨E,B,hc,hb,Sweep.ω,s,k,L,V,Q,R,d,e,rows,hm,entries⟩
  apply (((cylinderProof (retractEquivalence f) hr y).2 r hl).2 0).2.mp
  have ht : IsCellular (top f) :=
    mapsCell (top f) (fun _ => CellLabel.top) (fun j _ _ => by cases j <;> rfl)
  obtain ⟨i,u,hu,hi,intoTop⟩ := cellMap e d (top f) (fun _ => rfl) ht hb
  let t := fun n => (((DeckChains.Assembly.absCell hb n).sumCongr (Equiv.refl _)).trans
    (allLabels f hf hX b n)).trans (DeckChains.Assembly.absCell hc n).symm
  apply splitCells ext e d i r t
  · intro n a
    apply intoTop
    intro w
    apply Prod.ext
    · change characteristic (Space f) n (CellLabel.top a.val) w = top f (((k n a).val w).val.1)
      rw [show ((k n a).val w).val.1 = _ from (k n a).property w]
      cases n <;> rfl
    · cases n <;> rfl
  · intro n a
    apply onTop
    intro w
    apply Prod.ext
    · rw [show ((k n a).val w).val.1 = _ from (k n a).property w]
      cases n <;> rfl
    · cases n <;> rfl
  obtain ⟨J,hJ,hval,hrows⟩ := hu.1
  let F := liftMap P R f (fun _ => rfl) (fun _ _ hx => Cells.cellular_skeletonLT f hf hx)
  have hF : MapsTo F.map P.B.carrier R.B.carrier := by
    rw [P.carrier,ha,preimage_empty]; exact mapsTo_empty _ _
  let T := liftTrack P Q ha ((cylinder f).comp ⟨Prod.swap,continuous_swap⟩)
    (fun _ _ => rfl) (by
      intro j n w hw
      cases j
      · exact Cells.bottom_skeletonLT f hw
      · change cylinder f (w,1) ∈ skeletonLT _ n
        rw [cylinder_one]
        exact Cells.top_skeletonLT f (Cells.cellular_skeletonLT f hf hw))
    (fun _ t _ hx => Cells.cylinder_skeletonLT f hf hx t)
  have endpoint : ∀ z, (T.ends true).map z = J.map (F.map z) := by
    intro z
    apply Subtype.ext
    rw [hval]
    exact Prod.ext (cylinder_one f z.val.1) rfl
  intro a
  let c := rel ha (b a)
  let v := t 0 (.inr a)
  let w := t 1 (.inr a)
  let j := P.idx 0 ⟨c,l 0 c⟩
  let j₀ := Q.idx 0 ⟨v,s 0 v⟩
  let j₁ := Q.idx 1 ⟨w,s 1 w⟩
  let z := diskClass P.B 0 j (Sweep.ω 0)
  have he : prism T 0 z = diskClass Q.B 1 j₁ (Sweep.ω 1) := by
    apply disk_push T 0 j j₁ _ (Sweep.ω 0) (nextOrient 0 (Sweep.ω 0))
      (EquivariantPrismChains.prismOrientation 0 (Sweep.ω 0)).choose_spec
    intro w'
    dsimp only [j,j₁]
    rw [P.chart,Q.chart]
    let p := DiskCylinder.parametrization 0 w'
    exact Subtype.ext (Prod.ext (congrArg (fun x => cylinder f (x,p.2)) ((l 0 c).property p.1)) rfl)
  have hbot : endMap T false 0 z = diskClass Q.B 0 j₀ (Sweep.ω 0) := by
    apply push_disk _ _ _ _ j j₀
    intro w'
    dsimp only [j,j₀]
    rw [P.chart,Q.chart]
    exact Subtype.ext (Prod.ext (congrArg (bottom f) ((l 0 c).property w')) rfl)
  let x := layerPush P.B R.B F hF 0 z
  refine ⟨readRows (e.index 0) (R.coord 0 x),?_⟩
  have hd := prism_delta_zero T z
  rw [hbot,end_comp T F J hF hJ endpoint] at hd
  have he' : Q.coord 1 (prism T 0 z) = Finsupp.single w 1 :=
    (congrArg (Q.coord 1) he).trans (Q.gen 1 w)
  have hb' : Q.coord 0 (diskClass Q.B 0 j₀ (Sweep.ω 0)) = Finsupp.single v 1 := Q.gen 0 v
  change C.d (↑(0 : ℕ)) (vec d w) = i.app (↑(0 : ℕ)) _ - vec d v
  rw [← read_vec,← read_vec,← he',enumBoundary,Q.boundary_eq,hd,map_sub,hb',map_sub,
    read_layer e d J hJ i u hi hrows]
  rfl
end Whiskers

/-- The two homotopy inverses are simple in the componentwise sense.
The collapse is a strong deformation retraction relative to the entire top. -/
theorem simple_expansion {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [ConnectedSpace Y] [Finite (Σ n, Cell Y n)]
    (f : C(X,Y)) (hf : IsCellular f) (hX : ∀ n, 0 < n → IsEmpty (Cell X n))
    {m : ℕ} (b : Fin m ≃ Cell X 0) (ext : TubeSpec.extensionTorsion) :
    letI := Cells.cwStructure f hf
    Finite (Σ n, Cell (Space f) n) →
    SimpleSpec.simple (top f) ∧ SimpleSpec.simple (retract f) ∧
    TubeTargetSpec.Cancellation (top f) (retract f) m ∧
    (∀ z, Function.Bijective (inducedAt (retract f) z)) ∧
    (∀ y, retract f (top f y) = y) ∧
    (∃ h : (ContinuousMap.id (Space f)).Homotopy ((top f).comp (retract f)),
        ∀ t y, h (t,top f y) = top f y) := by
  let := Cells.cwStructure f hf
  intro fin
  have := cylinderConnected f
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have h := connected_simple (retractEquivalence f) (top f y)
    (collapse_zero f hf hX b ext y fin)
  exact ⟨inverseProof (retractEquivalence f) h,h,cancellation f hf hX b,
    coefficients f,retract_top f,slide_fixed f⟩

end IndexGeometry.TOP08.TubeTarget

namespace IndexGeometry.TOP08.TubeTarget.Local
open Set
open PDSpec LocalSpec P202Specs.SingularChains P202Specs.AlexanderWhitney
open scoped Classical Simplicial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {n p q : ℕ}

abbrev Sim (X : Type) [TopologicalSpace X] (j : ℕ) := Simplex (TopCat.of X) j

open Cap (post)

abbrev Ch {X : Type} [TopologicalSpace X] (L : System.{0,0} X) (j : ℕ) :=
  Cn (X := TopCat.of X) L j

abbrev CoCh {X : Type} [TopologicalSpace X] (L : System.{0,0} X) (j : ℕ) :=
  Co (X := TopCat.of X) L j

abbrev ins {X : Type} [TopologicalSpace X] (L : System.{0,0} X) (s : Sim X n) :=
  insertCoeff L (@point (TopCat.of X) n) s

variable (f : C(X,Y)) (L : System.{0,0} Y)

def direct (j : ℕ) : Ch (pull f L) j →ₗ[ℤ] Ch L j :=
  DirectSum.toModule ℤ _ _ (fun s => ins L (post f s))

lemma direct_ins (s : Sim X n) (x : L.F (point (post f s))) :
    direct f L n (ins (pull f L) s x) = ins L (post f s) x := by
  unfold direct ins insertCoeff
  rw [DirectSum.toModule_lof]; rfl

def restrict (j : ℕ) : CoCh L j →ₗ[ℤ] CoCh (pull f L) j :=
  LinearMap.pi fun s => LinearMap.proj (post f s)

lemma restrict_delta (a : CoCh L n) :
    delta (X := TopCat.of X) (pull f L) n (restrict f L n a) =
      restrict f L (n+1) (delta (X := TopCat.of Y) L n a) := by
  funext s
  rfl

lemma direct_d (z : Ch (pull f L) (n+1)) :
    direct f L n (d (X := TopCat.of X) (pull f L) n z) =
      d (X := TopCat.of Y) L n (direct f L (n+1) z) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | of s x =>
    change direct f L n (d (X := TopCat.of X) (pull f L) n (ins (pull f L) s x)) = d (X := TopCat.of Y) L n (direct f L _ (ins (pull f L) s x))
    rw [direct_ins]
    unfold d ins insertCoeff
    rw [DirectSum.toModule_lof,DirectSum.toModule_lof,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.smul_apply,map_zsmul,LinearMap.comp_apply]
    congr 1
    exact direct_ins f L (face i s) _

lemma direct_cap (e : p+q=n) (a : CoCh L p) (z : Chains ℤ (TopCat.of X) n) :
    direct f L q (cap (X := TopCat.of X) (pull f L) e (restrict f L p a) z) =
      cap (X := TopCat.of Y) L e a (absPush f n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single s m =>
    change _ = cap L e a (Finsupp.mapDomain (post f) (Finsupp.single s m))
    rw [Finsupp.mapDomain_single]
    unfold cap
    simp only [Finsupp.llift_apply,Finsupp.lift_apply,Finsupp.sum_single_index,zero_smul,map_zsmul]
    congr 1
    exact direct_ins f L (interval s p q e.le) _

variable (g : X ≃ₜ Y)
abbrev cm (g : X ≃ₜ Y) : C(X,Y) := ⟨g,g.continuous⟩

def simEquiv (n : ℕ) : Sim X n ≃ Sim Y n where
  toFun := post (cm g)
  invFun := post (cm g.symm)
  left_inv s := by
    apply (simplexEquiv _ _).injective
    exact ContinuousMap.ext fun t => g.symm_apply_apply (simplexEquiv _ _ s t)
  right_inv s := by
    apply (simplexEquiv _ _).injective
    exact ContinuousMap.ext fun t => g.apply_symm_apply (simplexEquiv _ _ s t)

lemma restrict_bij (n : ℕ) : Function.Bijective (restrict (cm g) L n) :=
  (Equiv.piCongrLeft' (fun s : Sim Y n => L.F (point s)) (simEquiv g n).symm).bijective

def back (n : ℕ) : Ch L n ≃ₗ[ℤ] Ch (pull (cm g) L) n :=
  DirectSum.lequivCongrLeft ℤ (M := fun s : Sim Y n => L.F (point s)) (simEquiv g n).symm

lemma back_direct (x : Ch (pull (cm g) L) n) :
    back L g n (direct (cm g) L n x) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | of s x =>
    change back L g n (direct (cm g) L n (ins _ s x)) = ins _ s x
    rw [direct_ins]
    exact DirectSum.lequivCongrLeft_lof (R := ℤ)
      (M := fun s : Sim Y n => L.F (point s)) (e := (simEquiv g n).symm) rfl _ _ rfl

lemma direct_bij (n : ℕ) : Function.Bijective (direct (cm g) L n) := by
  have h : ⇑(direct (cm g) L n) = ⇑(back L g n).symm :=
    funext fun x => (back L g n).injective ((back_direct L g x).trans
      ((back L g n).apply_symm_apply x).symm)
  rw [h]
  exact (back L g n).symm.bijective

/-- The four comparisons needed for transport of cap duality. The last
two use representatives modulo boundaries and coboundaries. -/
structure Comparisons (A B : Set X) (U V : Set Y) : Prop where
  coClosed : ∀ {j} (a : CoCh L j), cocycle (X := TopCat.of Y) L U a →
    cocycle (X := TopCat.of X) (pull f L) A (restrict f L j a)
  coExact : ∀ {j} (a : CoCh L j), cocycle (X := TopCat.of Y) L U a →
    (cobounds (X := TopCat.of X) (pull f L) A j (restrict f L j a) ↔
      cobounds (X := TopCat.of Y) L U j a)
  closed : ∀ {j} (x : Ch (pull f L) j), cycle (X := TopCat.of X) (pull f L) B j x →
    cycle (X := TopCat.of Y) L V j (direct f L j x)
  exactAt : ∀ {j} (x : Ch (pull f L) j), cycle (X := TopCat.of X) (pull f L) B j x →
    (bounds (X := TopCat.of Y) L V (direct f L j x) ↔
      bounds (X := TopCat.of X) (pull f L) B x)
  extendCo : ∀ {j} (a : CoCh (pull f L) j), cocycle (X := TopCat.of X) (pull f L) A a →
    ∃ b : CoCh L j, cocycle (X := TopCat.of Y) L U b ∧ restrict f L j b = a
  represent : ∀ {j} (x : Ch L j), cycle (X := TopCat.of Y) L V j x →
    ∃ y : Ch (pull f L) j, cycle (X := TopCat.of X) (pull f L) B j y ∧
      bounds (X := TopCat.of Y) L V (x - direct f L j y)

lemma add_bounds {X : Type} [TopologicalSpace X] {L : System.{0,0} X}
    {V : Set X} {x y : Ch L n} (hx : bounds (X := TopCat.of X) L V x)
    (hy : bounds (X := TopCat.of X) L V y) : bounds (X := TopCat.of X) L V (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a+b,?_⟩
  rw [map_add,add_sub_add_comm]
  intro s hs
  exact (DFinsupp.add_apply _ _ _).trans (by rw [ha s hs,hb s hs,add_zero])

lemma sub_cycle {X : Type} [TopologicalSpace X] {L : System.{0,0} X}
    {V : Set X} {x y : Ch L n} (hx : cycle (X := TopCat.of X) L V n x)
    (hy : cycle (X := TopCat.of X) L V n y) : cycle (X := TopCat.of X) L V n (x-y) := by
  cases n with
  | zero => trivial
  | succ n =>
    change supported (X := TopCat.of X) L V (d (X := TopCat.of X) L n (x-y))
    rw [map_sub]
    intro s hs
    exact (DFinsupp.sub_apply _ _ _).trans (by rw [hx s hs,hy s hs,sub_self])

theorem transportCap {A B : Set X} {U V : Set Y} (h : Comparisons f L A B U V)
    (z : Chains ℤ (TopCat.of X) n)
    (hz : capDuality (X := TopCat.of X) (pull f L) A B z) :
    capDuality (X := TopCat.of Y) L U V (absPush f n z) := by
  constructor
  · intro p q e
    constructor
    · intro a ha
      obtain ⟨h₁,h₂⟩ := (hz.1 p q e).1 _ (h.coClosed a ha)
      rw [← direct_cap]
      exact ⟨h.closed _ h₁,(h.exactAt _ h₁).trans (h₂.trans (h.coExact a ha))⟩
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := h.represent x hx
      obtain ⟨a,ha,he⟩ := (hz.1 p q e).2 y hy
      obtain ⟨b,hb,rfl⟩ := h.extendCo a ha
      have hd := ((hz.1 p q e).1 _ ha).1
      have hf := add_bounds hxy ((h.exactAt _ (sub_cycle hy hd)).mpr he)
      rw [map_sub,direct_cap,sub_add_sub_cancel] at hf
      exact ⟨b,hb,hf⟩
  · intro k hk
    constructor
    · exact fun a ha => (h.coExact a ha).mp ((hz.2 k hk).1 _ (h.coClosed a ha))
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := h.represent x hx
      have he := add_bounds hxy ((h.exactAt _ hy).mpr ((hz.2 k hk).2 y hy))
      rwa [sub_add_cancel] at he

lemma empty_supported {X : Type} [TopologicalSpace X] (L : System.{0,0} X) (x : Ch L n) :
    supported (X := TopCat.of X) L ∅ x ↔ x = 0 := by
  constructor
  · intro h
    exact DFinsupp.ext fun s => h s (fun hs => (hs (.single 0)).elim)
  · rintro rfl _ _
    rfl

lemma empty_vanish {X : Type} [TopologicalSpace X] (L : System.{0,0} X) (a : CoCh L n) :
    vanishes (X := TopCat.of X) L ∅ a := fun _ h => (h (.single 0)).elim

lemma direct_cycle (x : Ch (pull (cm g) L) n) :
    cycle (X := TopCat.of Y) L ∅ n (direct (cm g) L n x) ↔
    cycle (X := TopCat.of X) (pull (cm g) L) ∅ n x := by
  cases n with
  | zero => exact Iff.rfl
  | succ n =>
    simp only [cycle]
    rw [empty_supported,empty_supported,← direct_d]
    exact map_eq_zero_iff _ (direct_bij L g n).injective

lemma direct_bounds (x : Ch (pull (cm g) L) n) :
    bounds (X := TopCat.of Y) L ∅ (direct (cm g) L n x) ↔
    bounds (X := TopCat.of X) (pull (cm g) L) ∅ x := by
  unfold bounds
  simp_rw [empty_supported L,empty_supported (pull (cm g) L),sub_eq_zero]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨a,rfl⟩ := (direct_bij L g _).surjective b
    rw [← direct_d] at hb
    exact ⟨a,(direct_bij L g _).injective hb⟩
  · rintro ⟨b,hb⟩
    exact ⟨direct (cm g) L _ b,by rw [hb,direct_d]⟩

lemma restrict_cocycle (a : CoCh L n) :
    cocycle (X := TopCat.of X) (pull (cm g) L) ∅ (restrict (cm g) L n a) ↔
    cocycle (X := TopCat.of Y) L ∅ a := by
  unfold cocycle
  rw [and_iff_right (empty_vanish _ _),and_iff_right (empty_vanish _ _),restrict_delta]
  exact map_eq_zero_iff _ (restrict_bij L g _).injective

lemma restrict_cobounds (a : CoCh L n) :
    cobounds (X := TopCat.of X) (pull (cm g) L) ∅ n (restrict (cm g) L n a) ↔
    cobounds (X := TopCat.of Y) L ∅ n a := by
  cases n with
  | zero => exact map_eq_zero_iff _ (restrict_bij L g _).injective
  | succ n =>
    simp only [cobounds]
    constructor
    · rintro ⟨b,_,hb⟩
      obtain ⟨c,_,rfl⟩ := (restrict_bij L g _).surjective b
      rw [restrict_delta] at hb
      exact ⟨c,empty_vanish _ _,(restrict_bij L g _).injective hb⟩
    · rintro ⟨c,_,rfl⟩
      exact ⟨restrict (cm g) L _ c,empty_vanish _ _,restrict_delta _ _ _⟩

lemma homeo_comparisons : Comparisons (cm g) L ∅ ∅ ∅ ∅ where
  coClosed a := (restrict_cocycle L g a).mpr
  coExact a _ := restrict_cobounds L g a
  closed x := (direct_cycle L g x).mpr
  exactAt x _ := direct_bounds L g x
  extendCo a ha := by
    obtain ⟨b,rfl⟩ := (restrict_bij L g _).surjective a
    exact ⟨b,(restrict_cocycle L g b).mp ha,rfl⟩
  represent x hx := by
    obtain ⟨y,rfl⟩ := (direct_bij L g _).surjective x
    exact ⟨y,(direct_cycle L g y).mp hx,0,by rw [sub_self,map_zero,sub_self,empty_supported]⟩

lemma back_send (a : Cy (X := X) ∅ (n+1)) :
    send (f := cm g.symm) (A := ∅) (B := ∅) (mapsTo_empty _ _)
      (send (f := cm g) (A := ∅) (B := ∅) (mapsTo_empty _ _) a) = a := by
  apply Subtype.ext
  change absPush (cm g.symm) _ (absPush (cm g) _ a.val) = a.val
  rw [← abs_comp,show (cm g.symm).comp (cm g) = ContinuousMap.id X from
    ContinuousMap.ext g.symm_apply_apply,abs_id]

theorem orientation {u : Absolute (TopCat.of X) (n+1)} {v : Absolute (TopCat.of Y) (n+1)}
    (hu : orientedSpace.{0,0} (TopCat.of X) _ u)
    (he : degreeOne (X := TopCat.of X) (Y := TopCat.of Y) (TopCat.ofHom (cm g)) u v) :
    orientedSpace.{0,0} (TopCat.of Y) _ v := by
  obtain ⟨_,a,b,ha,hb,hab⟩ := he
  intro c hc M
  have h : Set.MapsTo (cm g) ∅ ∅ := Set.mapsTo_empty _ _
  have k : Set.MapsTo (cm g.symm) ∅ ∅ := Set.mapsTo_empty _ _
  have hb' : b = send h a := Subtype.ext hab.symm
  have Eq : cls (send k c) = u := by
    rw [← ha,← back_send g a]
    apply send_eq
    rw [hc,← hb,hb']
  have hz := (hu _ Eq (pull (cm g) M)).1
  have hd := transportCap _ _ (homeo_comparisons M g) _ hz
  have val : absPush (cm g) _ (send k c).val = c.val :=
    congrArg Subtype.val (back_send g.symm c)
  rw [val] at hd
  exact ⟨hd,hd⟩
end IndexGeometry.TOP08.TubeTarget.Local

namespace IndexGeometry.TOP08.TubeTarget
open P202.Cellular P202.Topology.MappingCylinder PDSpec DeckSpec TubeTargetSpec
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- Includes the duality tests on the identified boundary. -/
theorem oriented_classes {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] (A : Subcomplex X) (B : Subcomplex Y)
    (i : C(X,Y)) (r : C(Y,X)) (ri : ∀ x, r (i x) = x)
    (hB : B.carrier = i '' A.carrier)
    (n : ℕ) (hn : 0 < n) (z : Hrel A.carrier (n+1))
    (hz : boundaryOrientation.{0,0} (X := TopCat.of X) A.carrier _ z) :
    ∃ (e : A ≃ₜ B) (w : Hrel B.carrier (n+1)),
      (∀ a : A, (e a).val = i a.val) ∧
      pairDegreeOne (X := TopCat.of X) (Y := TopCat.of Y) (TopCat.ofHom i) z w ∧
      pairDegreeOne (X := TopCat.of Y) (Y := TopCat.of X) (TopCat.ofHom r) w z ∧
      (∃ (u : Absolute (TopCat.of A) n) (v : Absolute (TopCat.of B) n),
        inducedBoundary (X := TopCat.of X) A.carrier z u ∧
        inducedBoundary (X := TopCat.of Y) B.carrier w v ∧
        degreeOne (X := TopCat.of A) (Y := TopCat.of B)
          (TopCat.ofHom (Local.cm e)) u v ∧
        orientedSpace.{0,0} (TopCat.of A) _ u ∧ orientedSpace.{0,0} (TopCat.of B) _ v) ∧
      boundaryOrientation.{0,0} (X := TopCat.of Y) B.carrier _ w ∧ Moved A B i r z w := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨e,w,he,h₁,h₂,⟨u,v,hu,hv,d,o⟩,hm⟩ := classes A B i r ri hB z hz
    have o' := Local.orientation e o d
    exact ⟨e,w,he,h₁,h₂,⟨u,v,hu,hv,d,o,o'⟩,⟨v,hv,o'⟩,hm⟩

end IndexGeometry.TOP08.TubeTarget
namespace IndexGeometry.TOP08.TubeTarget.Prism
open DualCells FlagComparison LocalSpec P202Specs.SingularChains
open KTheoryFoundations.EquivariantPrismChains
open private singularPrismLinear singularPrismLinear_apply endpointSingularChain
  insertEndpoint cylinderTopMap from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EquivariantPrismChains
open scoped unitInterval Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Type} [TopologicalSpace X] {n k : ℕ}

abbrev Box (j : ℕ) := I × D j

open P202.CupProduct.DiagonalModels in
local instance box_contract (j : ℕ) : ContractibleSpace (Box j) := by
  have : ContractibleSpace (D j) :=
    (Homeomorph.ulift : model.{0} j ≃ₜ D j).contractibleSpace_iff.mp (model_contractible j)
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,le_rfl,zero_le_one⟩
  infer_instance

variable (L : System.{0,0} X) (H : C(I × X,X))

def sweep (s : S X n) : C(Box n,X) :=
  ⟨fun z => H (z.1,eval s z.2), H.continuous.comp
    (continuous_fst.prodMk ((eval s).continuous.comp continuous_snd))⟩

abbrev origin (n : ℕ) : Box n := (0,base n)
def start : C(X,X) := ⟨fun x => H (0,x),H.continuous.comp (continuous_const.prodMk continuous_id)⟩

def travel (s : S X n) (u v : Box n) :=
  L.transport ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath u v)).map (sweep H s))

lemma triangle {W : Type} [TopologicalSpace W] [PathConnectedSpace W]
    (s : S X n) (f : C(W,Box n)) (x : Box n) (y z : W) :
    (travel L H s x (f y)).trans
      (L.transport ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y z)).map
        ((sweep H s).comp f))) = travel L H s x (f z) := by
  let a := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x (f y))
  let b := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y z)
  have h : Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x (f z)) =
      a.trans (b.map f) := Subsingleton.elim _ _
  ext v
  change L.transport ((b.map f).map (sweep H s)) (L.transport (a.map (sweep H s)) v) = _
  have he : (a.trans (b.map f)).map (sweep H s) =
      (a.map (sweep H s)).trans ((b.map f).map (sweep H s)) :=
    (FundamentalGroupoid.map (sweep H s)).map_comp a (b.map f)
  rw [← L.comp,← he,← h]
  rfl

def weigh (s : S X n) (a : Co L k) :
    ZChain (Box n) k →ₗ[ℤ] L.F (start H (pt s)) :=
  Finsupp.linearCombination ℤ fun t =>
    (travel L H s (origin n) (pt t)).symm (a (Cap.post (sweep H s) t))

lemma weigh_one (s : S X n) (a : Co L k) (t : S (Box n) k) :
    weigh L H s a (unitChain t) =
      (travel L H s (origin n) (pt t)).symm (a (Cap.post (sweep H s) t)) := by
  rw [weigh,unitChain,Finsupp.linearCombination_single,one_smul]

lemma weigh_boundary (s : S X n) {a : Co L k} (ha : δ L a = 0)
    (z : ZChain (Box n) (k+1)) : weigh L H s a (integralD (Box n) k z) = 0 := by
  refine evaluate_zero ((weigh L H s a).comp (integralD (Box n) k)) z ?_
  intro t _
  rw [LinearMap.comp_apply,unitChain,integralD_one,map_sum]
  have E := congrFun ha (Cap.post (sweep H s) t)
  unfold δ at E
  have G := congrArg (travel L H s (origin n) (pt t)).symm E
  erw [map_zero,map_sum] at G
  refine Eq.trans (Finset.sum_congr rfl ?_) G
  intro i _
  erw [map_zsmul,map_zsmul,weigh_one]
  have h := triangle L H s (eval t) (origin n) (base _) (faceInclusion i (base k))
  exact congrArg (_ • ·) (congrArg (fun e : L.F (start H (pt s)) ≃+ L.F
    (pt (Cap.post (sweep H s) (face i t))) =>
    e.symm (a (Cap.post (sweep H s) (face i t)))) h.symm)

def side (i : Fin (n+2)) : C(Box n,Box (n+1)) :=
  ⟨fun w => (w.1,faceInclusion i w.2),by fun_prop⟩

lemma weigh_face (s : S X (n+1)) (i : Fin (n+2)) (a : Co L k) (z : ZChain (Box n) k) :
    (DualCells.edge (pull (start H) L) s i).symm (weigh L H (face i s) a z) =
      weigh L H s a (pushZ (side i) k z) := by
  rw [basis_expansion z,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,pushZ_unit,weigh_one,weigh_one]
  have h := triangle L H s (side i) (origin _) (origin _) (pt t)
  have e : DualCells.edge (pull (start H) L) s i =
      travel L H s (origin _) (side i (origin _)) := by
    let j : C(D (n+1),Box (n+1)) := ⟨fun w => (0,w),by fun_prop⟩
    let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (base (n+1))
      (faceInclusion i (base n)))
    change L.transport ((p.map j).map (sweep H s)) = _
    unfold travel
    rw [Subsingleton.elim (p.map j)
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (origin _) (side i (origin _))))]
  rw [e]
  exact congrArg (_ • ·) (congrArg (fun u : L.F (start H (pt s)) ≃+ L.F
    (pt (Cap.post (sweep H (face i s)) t)) =>
    u.symm (a (Cap.post (sweep H (face i s)) t))) h)

abbrev pr (j k : ℕ) := singularPrismLinear (TopCat.of (D j)) k

lemma natural (i : Fin (n+2)) (z : ZChain (D n) n) :
    pushZ (side i) (n+1) (pr n n z) =
      pr (n+1) n (pushZ (faceInclusion i) n z) := by
  unfold pr
  rw [singularPrismLinear_apply,singularPrismLinear_apply]
  exact singularPrism_natural (TopCat.ofHom (faceInclusion i)) n z

def primitive (a : Co L (n+1)) : Co (pull (start H) L) n := fun s =>
  weigh L H s a (pr n n (unitChain (standard n)))

lemma primitive_delta (a : Co L (n+1)) (s : S X (n+1)) :
    δ (pull (start H) L) (primitive L H a) s =
      weigh L H s a (pr (n+1) n
        (integralD (D (n+1)) n (unitChain (standard (n+1))))) := by
  rw [δ,unitChain,integralD_one,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,map_zsmul,primitive,weigh_face,natural,pushZ_unit]
  rfl

abbrev endChain (b : Bool) (n : ℕ) :=
  endpointSingularChain (TopCat.of (D n)) b n (unitChain (standard n))

lemma start_eval (s : S X n) (a : Co L n) :
    weigh L H s a (endChain false n) = a (Cap.post (start H) s) := by
  let j := (insertEndpoint (TopCat.of (D n)) false).hom
  change weigh L H s a (pushZ j n (unitChain (standard n))) = _
  rw [pushZ_unit,weigh_one]
  have E : travel L H s (origin n) (origin n) = AddEquiv.refl _ := by
    unfold travel
    rw [Subsingleton.elim (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (origin n)
      (origin n))) (Path.Homotopic.Quotient.refl _)]
    exact AddEquiv.ext (L.refl _)
  exact congrArg (fun e : L.F (start H (pt s)) ≃+ L.F (start H (pt s)) =>
    e.symm (a (Cap.post (start H) s))) E

variable {A : Set X}
lemma finish_eval (s : S X n) (a : Co L n) (ha : vanishes L A a)
    (h : ∀ x, H (1,x) ∈ A) : weigh L H s a (endChain true n) = 0 := by
  let j := (insertEndpoint (TopCat.of (D n)) true).hom
  change weigh L H s a (pushZ j n (unitChain (standard n))) = _
  rw [pushZ_unit,weigh_one]
  rw [ha]
  · exact map_zero _
  · exact fun w => h (eval s w)

lemma primitive_vanish (a : Co L (n+1)) (ha : vanishes L A a)
    (h : ∀ t x, x ∈ A → H (t,x) ∈ A) :
    vanishes (pull (start H) L) A (primitive L H a) := by
  intro s hs
  apply evaluate_zero
  intro t _
  erw [weigh_one,ha]
  · exact map_zero _
  · exact fun w => h _ _ (hs (eval t w).2)

lemma exact_zero (a : Co L 0) (ha : cocycle L A a) (h : ∀ x, H (1,x) ∈ A)
    (s : S X 0) : a (Cap.post (start H) s) = 0 := by
  have u := weigh_boundary L H s ha.2 (pr 0 0 (unitChain (standard 0)))
  unfold pr at u
  rw [singularPrismLinear_apply] at u
  have e := (congrArg (⇑(weigh L H s a)) (singularPrism_boundary_zero (TopCat.of (D 0)) (unitChain (standard 0)))).symm.trans u
  rw [map_sub,finish_eval L H s a ha.1 h,
    start_eval] at e
  exact (sub_eq_zero.mp e).symm

lemma exact_succ (a : Co L (n+1)) (ha : cocycle L A a) (h : ∀ x, H (1,x) ∈ A)
    (s : S X (n+1)) :
    δ (pull (start H) L) (primitive L H a) s = -a (Cap.post (start H) s) := by
  have u := weigh_boundary L H s ha.2 (pr (n+1) (n+1) (unitChain (standard (n+1))))
  unfold pr at u
  rw [singularPrismLinear_apply] at u
  have e := (congrArg (⇑(weigh L H s a)) (singularPrism_boundary (TopCat.of (D (n+1))) n (unitChain (standard (n+1))))).symm.trans u
  rw [map_sub,map_sub,
    finish_eval L H s a ha.1 h,start_eval,zero_sub] at e
  rw [primitive_delta,pr,singularPrismLinear_apply]
  exact (sub_eq_zero.mp e).symm

lemma co_fill (h₀ : start H = ContinuousMap.id X) (h₁ : ∀ x, H (1,x) ∈ A)
    (hA : ∀ t x, x ∈ A → H (t,x) ∈ A) (a : Co L n) (ha : cocycle L A a) :
    exactCo L A a := by
  cases n with
  | zero =>
    have e := exact_zero L H a ha h₁
    rw [h₀] at e
    exact funext e
  | succ n =>
    have aux : ∃ b : Co (pull (start H) L) n, vanishes (pull (start H) L) A b ∧
        ∀ s, δ (pull (start H) L) b s = -a (Cap.post (start H) s) :=
      ⟨primitive L H a,primitive_vanish L H a ha.1 hA,exact_succ L H a ha h₁⟩
    rw [h₀] at aux
    obtain ⟨b,hb,h⟩ := aux
    let c : Co L n := b
    refine ⟨-c,fun s hs => by rw [Pi.neg_apply,show c s = 0 from hb s hs,neg_zero],?_⟩
    funext s
    have eq : δ L c s = -a s := h s
    simp only [δ,Pi.neg_apply,map_neg,smul_neg,Finset.sum_neg_distrib]
    exact (congrArg Neg.neg eq).trans (neg_neg _)

def boundaries (A : Set X) (n : ℕ) : Submodule ℤ (Cn L n) where
  carrier := {x | bounds L A x}
  zero_mem' := ⟨0,by rw [map_zero,sub_zero]; exact fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨v,hv⟩ ⟨w,hw⟩
    refine ⟨v+w,?_⟩
    rw [map_add,add_sub_add_comm]
    intro s hs
    rw [DFinsupp.add_apply,hv s hs,hw s hs,add_zero]
  smul_mem' := by
    rintro m x ⟨v,hv⟩
    refine ⟨m • v,?_⟩
    rw [map_smul,← smul_sub]
    intro s hs
    rw [DFinsupp.smul_apply,hv s hs,smul_zero]

lemma annihilate {B : Type} [AddCommGroup B] (a : Co (dualSystem L B) n)
    (ha : exactCo (dualSystem L B) A a) (x : Cn L n) (hx : cycle L A x) :
    pairing L a x = 0 := by
  cases n with
  | zero =>
    change a = 0 at ha
    exact pairing_zero L a x fun s _ => congrFun ha s
  | succ n =>
    obtain ⟨b,hb,rfl⟩ := ha
    rw [← pairing_d]
    change onSet L A (d L n x) at hx
    exact pairing_zero L b _ fun s hs => hb s (Classical.byContradiction fun hn => hs (hx s hn))

lemma chain_fill (h₀ : start H = ContinuousMap.id X) (h₁ : ∀ x, H (1,x) ∈ A)
    (hA : ∀ t x, x ∈ A → H (t,x) ∈ A) (x : Cn L n) (hx : cycle L A x) :
    bounds L A x := by
  let R := boundaries L A n
  let E := dualSystem L (Cn L n ⧸ R)
  let a : Co E n := fun s => R.mkQ.comp (incl L s)
  have hp : pairing L a = R.mkQ := by
    apply DirectSum.linearMap_ext
    intro s
    exact LinearMap.ext (pairing_incl L a s)
  have hc : cocycle E A a := by
    constructor
    · intro s hs
      change R.mkQ.comp (incl L s) = 0
      apply LinearMap.ext
      intro v
      apply (Submodule.Quotient.mk_eq_zero R).mpr
      refine ⟨0,?_⟩
      rw [map_zero,sub_zero]
      intro t ht
      exact DirectSum.of_eq_of_ne _ _ _ (fun e => ht (e.symm ▸ hs))
    · funext s
      change (show L.F (pt s) →ₗ[ℤ] _ from δ E a s) = 0
      apply LinearMap.ext
      intro v
      change (show L.F (pt s) →ₗ[ℤ] _ from δ E a s) v = 0
      rw [← pairing_incl L (δ E a),← pairing_d,hp]
      apply (Submodule.Quotient.mk_eq_zero R).mpr
      refine ⟨incl L s v,?_⟩
      rw [sub_self]
      exact fun _ _ => rfl
  have e := annihilate L a (co_fill E H h₀ h₁ hA a hc) x hx
  rw [hp] at e
  exact (Submodule.Quotient.mk_eq_zero R).mp e

end IndexGeometry.TOP08.TubeTarget.Prism

namespace IndexGeometry.TOP08.TubeTarget.Prism
open DualCells FlagComparison LocalSpec Local P202Specs.SingularChains
open Cap (post)
open scoped unitInterval Classical
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  {i : C(X,Y)} {r : C(Y,X)} (ri : ∀ x, r (i x) = x) (L : System.{0,0} Y)
  {A B : Set X}
include ri

lemma sim_inj : Function.Injective (fun s : S X n => post i s) := by
  have h : Function.LeftInverse (fun s : S Y n => post r s) (fun s => post i s) := by
    intro s
    apply (simplexEquiv _ _).injective
    exact ContinuousMap.ext fun t => ri (eval s t)
  exact h.injective

lemma lift_inside (s : S Y n) (hs : inside (i '' A) s) :
    ∃ t : S X n, inside A t ∧ post i t = s := by
  refine ⟨post r s,?_,?_⟩
  · intro u
    obtain ⟨x,hx,e⟩ := hs u
    change r (eval s u) ∈ A
    rwa [← e,ri]
  · apply (simplexEquiv _ _).injective
    apply ContinuousMap.ext
    intro u
    obtain ⟨x,hx,e⟩ := hs u
    change i (r (eval s u)) = eval s u
    rw [← e,ri]

lemma extend (a : Co (pull i L) n) : ∃ b : Co L n, restrict i L n b = a := by
  have h (s : S Y n) : ∃ v : L.F (pt s), ∀ t : S X n, post i t = s → HEq v (a t) := by
    by_cases e : ∃ t : S X n, post i t = s
    · obtain ⟨t,rfl⟩ := e
      refine ⟨a t,fun u hu => ?_⟩
      rw [show u = t from sim_inj ri hu]
    · exact ⟨0,fun t ht => (e ⟨t,ht⟩).elim⟩
  choose b hb using h
  exact ⟨b,funext fun t => eq_of_heq (hb _ t rfl)⟩

lemma vanish_iff (a : Co L n) :
    vanishes (pull i L) A (restrict i L n a) ↔ vanishes L (i '' A) a := by
  refine ⟨fun h s hs => ?_,fun h t ht => h _ (fun u => ⟨_,ht u,rfl⟩)⟩
  obtain ⟨t,ht,rfl⟩ := lift_inside ri s hs
  exact h t ht

lemma at_post (x : Cn (pull i L) n) (s : S X n) : direct i L n x (post i s) = x s := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]; rfl
  | add x y hx hy => rw [map_add,DFinsupp.add_apply,hx,hy]; rfl
  | of t v =>
    change direct i L n (ins _ t v) (post i s) = ins _ t v s
    rw [direct_ins]
    by_cases e : s = t
    · subst t
      trans v
      · exact DirectSum.of_eq_same _ _
      · symm; exact DirectSum.of_eq_same _ _
    · trans 0
      · exact DirectSum.of_eq_of_ne _ _ _ (fun h => e (sim_inj ri h))
      · symm; exact DirectSum.of_eq_of_ne _ _ _ e

lemma supported_iff (x : Cn (pull i L) n) :
    onSet L (i '' B) (direct i L n x) ↔ onSet (pull i L) B x := by
  constructor
  · intro h s hs
    rw [← at_post ri L]
    apply h
    intro he
    obtain ⟨t,ht,e⟩ := lift_inside ri _ he
    exact hs (sim_inj ri e ▸ ht)
  · intro h s hs
    rw [← DirectSum.sum_support_of x,map_sum,DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun t ht => ?_
    have H : inside B t := Classical.byContradiction fun hn =>
      DFinsupp.mem_support_iff.mp ht (h t hn)
    change direct i L n (ins _ t (x t)) s = 0
    rw [direct_ins]
    apply DirectSum.of_eq_of_ne
    rintro rfl
    exact hs fun u => ⟨_,H u,rfl⟩

lemma lift_chain (x : Cn L n) (hx : onSet L (Set.range i) x) :
    ∃ y : Cn (pull i L) n, direct i L n y = x := by
  change x ∈ LinearMap.range (direct i L n)
  rw [← DirectSum.sum_support_of x]
  apply Submodule.sum_mem
  intro s hs
  have h : inside (i '' Set.univ) s := by
    rw [Set.image_univ]
    exact Classical.byContradiction fun hn => DFinsupp.mem_support_iff.mp hs (hx s hn)
  obtain ⟨t,_,rfl⟩ := lift_inside ri _ h
  exact ⟨ins _ t _,direct_ins i L t _⟩

variable {H : C(I × Y,Y)} (h₀ : start H = ContinuousMap.id Y)
  (h₁ : ∀ y, H (1,y) ∈ Set.range i)
  (hA : ∀ t y, y ∈ Set.range i → H (t,y) ∈ Set.range i)

lemma van_range (a : Co L n) : vanishes L (Set.range i) a ↔ restrict i L n a = 0 := by
  rw [← Set.image_univ,← vanish_iff ri]
  exact ⟨fun h => funext fun t => h t (fun _ => Set.mem_univ _),fun h t _ => congrFun h t⟩

include h₀ h₁ hA

lemma lift_co (a : Co (pull i L) n) (ha : cocycle (pull i L) A a) :
    ∃ b : Co L n, cocycle L (i '' A) b ∧ restrict i L n b = a := by
  obtain ⟨b,rfl⟩ := extend ri L a
  have hv : vanishes L (Set.range i) (δ L b) := (van_range ri L _).mpr ha.2
  obtain ⟨c,hc,dc⟩ := co_fill L H h₀ h₁ hA _ ⟨hv,δ_squared L b⟩
  have e : restrict i L n (b-c) = restrict i L n b := by
    rw [map_sub,(van_range ri L _).mp hc,sub_zero]
  refine ⟨b-c,⟨(vanish_iff ri L _).mp ?_,by rw [delta_sub,dc,sub_self]⟩,e⟩
  rw [e]
  exact ha.1

lemma co_exact (a : Co L n) (ha : cocycle L (i '' A) a) :
    exactCo (pull i L) A (restrict i L n a) ↔ exactCo L (i '' A) a := by
  cases n with
  | zero =>
    constructor
    · intro he
      exact co_fill L H h₀ h₁ hA a ⟨(van_range ri L _).mpr he,ha.2⟩
    · intro he
      change a = 0 at he
      exact he ▸ map_zero (restrict i L 0)
  | succ n =>
    constructor
    · rintro ⟨b,hb,db⟩
      obtain ⟨c,rfl⟩ := extend ri L b
      have hv : vanishes L (Set.range i) (δ L c - a) := by
        apply (van_range ri L _).mpr
        rw [map_sub]
        exact sub_eq_zero.mpr db
      obtain ⟨u,hu,du⟩ := co_fill L H h₀ h₁ hA _ ⟨hv,by rw [delta_sub,δ_squared,ha.2,sub_zero]⟩
      refine ⟨c-u,?_,by rw [delta_sub,du,sub_sub_cancel]⟩
      apply (vanish_iff ri L _).mp
      rw [map_sub,(van_range ri L _).mp hu,sub_zero]
      exact hb
    · rintro ⟨c,hc,rfl⟩
      exact ⟨restrict i L n c,(vanish_iff ri L _).mpr hc,rfl⟩

omit ri h₀ h₁ hA in
lemma in_range {x : Cn L n} (hx : onSet L (i '' B) x) : onSet L (Set.range i) x := by
  intro s hs
  exact hx s fun e => hs fun t => Set.image_subset_range _ _ (e t)

omit ri h₀ h₁ hA in
lemma direct_bd (x : Cn (pull i L) (n+1)) :
    direct i L n (d (pull i L) n x) = d L n (direct i L (n+1) x) :=
  direct_d i L x

lemma chain_exact (x : Cn (pull i L) n) :
    bounds L (i '' B) (direct i L n x) ↔ bounds (pull i L) B x := by
  constructor
  · rintro ⟨w,hw⟩
    have h : onSet L (Set.range i) (direct i L n x) := by
      rw [← Set.image_univ, supported_iff ri]
      exact fun s hs => (hs fun _ => Set.mem_univ _).elim
    have hc : cycle L (Set.range i) w := by
      change onSet L (Set.range i) (d L n w)
      simpa only [sub_sub_cancel] using onSet_sub h (in_range L hw)
    obtain ⟨u,hu⟩ := chain_fill L H h₀ h₁ hA w hc
    obtain ⟨y,hy⟩ := lift_chain ri L _ hu
    refine ⟨y,(supported_iff ri L _).mp ?_⟩
    rw [map_sub,direct_bd,hy,map_sub,d_squared,sub_zero]
    exact hw
  · rintro ⟨w,hw⟩
    refine ⟨direct i L _ w,?_⟩
    rw [← direct_bd,← map_sub,supported_iff ri]
    exact hw

lemma lift_cycle (x : Cn L n) (hx : cycle L (i '' B) x) :
    ∃ y : Cn (pull i L) n, cycle (pull i L) B y ∧ bounds L (i '' B) (x-direct i L n y) := by
  have hc : cycle L (Set.range i) x := by
    cases n with
    | zero => trivial
    | succ n => exact in_range L (B := B) (i := i) (x := d L n x) hx
  obtain ⟨u,hu⟩ := chain_fill L H h₀ h₁ hA x hc
  obtain ⟨y,hy⟩ := lift_chain ri L _ hu
  refine ⟨y,?_,u,?_⟩
  · cases n with
    | zero => trivial
    | succ n =>
      apply (supported_iff ri L (B := B) (d _ n y)).mp
      rw [direct_bd,hy,map_sub,d_squared,sub_zero]
      exact hx
  · rw [hy,sub_sub_cancel,sub_self]
    exact fun _ _ => rfl

theorem comparisons (A B : Set X) : Comparisons i L A B (i '' A) (i '' B) := by
  constructor
  · intro j a ha
    refine ⟨(vanish_iff ri L _).mpr ha.1,?_⟩
    rw [restrict_delta,ha.2,map_zero]
  · intro j a ha
    have e := co_exact ri L h₀ h₁ hA (A := A) a ha
    cases j <;> exact e
  · intro j x hx
    cases j with
    | zero => trivial
    | succ j =>
      change onSet L (i '' B) (d L j (direct i L _ x))
      rw [← direct_bd,supported_iff ri]
      exact hx
  · intro j x _
    exact chain_exact ri L h₀ h₁ hA (B := B) x
  · intro j a ha
    exact lift_co ri L h₀ h₁ hA (A := A) a ha
  · intro j x hx
    cases j <;> exact lift_cycle ri L h₀ h₁ hA (B := B) x hx

end IndexGeometry.TOP08.TubeTarget.Prism

namespace IndexGeometry.TOP08.TubeTarget
open SmoothBoundaryOrientation LocalSpec DualCells TubeTargetSpec
open P202.Cellular P202.Topology.MappingCylinder
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

lemma duality_of_cap (L : System.{0,0} X) (A B : Set X) (z : ZChain X n)
    (hd : PDSpec.capDuality (X := TopCat.of X) L A B z) : duality L A B z := by
  constructor
  · intro p q e
    constructor
    · intro a ha
      have h := (hd.1 p q e).1 a ha
      rw [caps,cycles_iff,cobounds_iff] at h
      exact h
    · intro x hx
      obtain ⟨a,ha,he⟩ := (hd.1 p q e).2 x ((cycles_iff L B q x).mpr hx)
      rw [caps] at he
      exact ⟨a,ha,he⟩
  · exact ⟨fun k hk a ha => (cobounds_iff L A k a).mp ((hd.2 k hk).1 a ha),
      fun k hk x hx => (hd.2 k hk).2 x ((cycles_iff L B k x).mpr hx)⟩

theorem slide_caps {A : Set X} {B : Set Y} (i : C(X,Y)) (r : C(Y,X))
    (ri : ∀ x, r (i x) = x) (hB : B = i '' A)
    (h : (ContinuousMap.id Y).Homotopy (i.comp r)) (fixes : ∀ t x, h (t,i x) = i x)
    {z : Hrel A n} {w : Hrel B n}
    (hz : PDSpec.bothCaps.{0,0} (X := TopCat.of X) A z)
    (hw : PDSpec.pairDegreeOne (X := TopCat.of X) (Y := TopCat.of Y) (TopCat.ofHom i) z w) :
    PDSpec.bothCaps.{0,0} (X := TopCat.of Y) B w := by
  subst B
  obtain ⟨_,a,b,ha,hb,hab⟩ := hw
  intro c hc L
  have h₀ : Prism.start h.toContinuousMap = ContinuousMap.id Y :=
    ContinuousMap.ext h.map_zero_left
  have h₁ (y : Y) : h.toContinuousMap (1,y) ∈ Set.range i := ⟨r y,(h.map_one_left y).symm⟩
  have hs : ∀ t y, y ∈ Set.range i → h.toContinuousMap (t,y) ∈ Set.range i := by
    rintro t _ ⟨x,rfl⟩
    exact ⟨x,(fixes t x).symm⟩
  have hL := Prism.comparisons ri L h₀ h₁ hs A ∅
  have hR := Prism.comparisons ri L h₀ h₁ hs ∅ A
  rw [Set.image_empty] at hL hR
  obtain ⟨hl,hr'⟩ := hz a ha (pull i L)
  have left := Local.transportCap i L hL _ hl
  have right := Local.transportCap i L hR _ hr'
  change absPush i n a.val = b.val at hab
  rw [hab] at left right
  have diff := representative_difference b c (hb.trans hc.symm)
  have cy := representative_cycle c
  exact ⟨duality_bridge L _ _ _ (transfer_duality (.inl Set.Subset.rfl) cy diff
      (duality_of_cap L _ _ _ left)),
    duality_bridge L _ _ _ (transfer_duality (.inr Set.Subset.rfl) cy diff
      (duality_of_cap L _ _ _ right))⟩

open PDSpec P202Specs.Topology

theorem finite_expansion [CWStructure X] [CWStructure Y] [Finite (Σ j, Cell Y j)]
    (A : Subcomplex X) (B : Subcomplex Y) (i : C(X,Y)) (r : C(Y,X))
    (ri : ∀ x, r (i x) = x) (hB : B.carrier = i '' A.carrier)
    (slide : ∃ h : (ContinuousMap.id Y).Homotopy (i.comp r), ∀ t x, h (t,i x) = i x)
    (hn : 0 < n) (z : Hrel A.carrier (n+1))
    (hz : finitePair.{0,0} (X := TopCat.of X) A _ z) :
    ∃ (e : A ≃ₜ B) (w : Hrel B.carrier (n+1)),
      (∀ a : A, (e a).val = i a.val) ∧
      pairDegreeOne (X := TopCat.of X) (Y := TopCat.of Y) (TopCat.ofHom i) z w ∧
      pairDegreeOne (X := TopCat.of Y) (Y := TopCat.of X) (TopCat.ofHom r) w z ∧
      (∃ (u : Absolute (TopCat.of A) n) (v : Absolute (TopCat.of B) n),
        inducedBoundary (X := TopCat.of X) A.carrier z u ∧
        inducedBoundary (X := TopCat.of Y) B.carrier w v ∧
        degreeOne (X := TopCat.of A) (Y := TopCat.of B)
          (TopCat.ofHom (Local.cm e)) u v ∧
        orientedSpace.{0,0} (TopCat.of A) _ u ∧ orientedSpace.{0,0} (TopCat.of B) _ v) ∧
      finitePair.{0,0} (X := TopCat.of Y) B _ w ∧ Moved A B i r z w := by
  obtain ⟨h,hfix⟩ := slide
  obtain ⟨e,w,he,hw,hr,ho,hbw,hm⟩ := oriented_classes A B i r ri hB n hn z hz.2.2
  exact ⟨e,w,he,hw,hr,ho,⟨inferInstance,slide_caps i r ri hB h hfix hz.2.1 hw,hbw⟩,hm⟩

end IndexGeometry.TOP08.TubeTarget

namespace IndexGeometry.TOP08.TubeTarget.Cap
open P202.Cellular P202Specs.Topology JointTopology.Homotopy DeckSpec SmoothPDSpec
open P202.Topology SimpleMaps TubeTargetSpec
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

open CapFlagFactorSpec (down)

/-- On a connected target the componentwise projection condition on the
lifted sum is equality on the entire representative. -/
lemma projected [ConnectedSpace X] (b : X)
    (x : DualCells.ZChain X n) (w : DualCells.ZChain (IdSpace b) n)
    (h : DualCells.supported (connectedComponent b)ᶜ
      (x - (show DualCells.ZChain X n from push (down b) n w))) :
    x = push (down b) n w := by
  apply sub_eq_zero.mp
  apply Finsupp.ext
  intro s
  by_contra he
  have H := h s (Finsupp.mem_support_iff.mpr he) (DualCells.base n)
  simp [PreconnectedSpace.connectedComponent_eq_univ] at H

variable [CWStructure X] [CWStructure Y]

/-- Both choices of the relative side use the same lift of the inclusion.
The old representative can depend on the basepoint and on the side. Its
image represents the specified transported class by degree one. -/
theorem zero_at [ConnectedSpace X] [ConnectedSpace Y]
    {i : C(X,Y)} {r : C(Y,X)} {c : Y} (l : Lifts.Data i r c)
    (enlarge : ∀ (A : Subcomplex X) (T : Subcomplex Y), T.carrier = i '' A.carrier →
      ∀ (C : Chains (Pi1 X (r c))) (P : Model A (r c) C),
        Nonempty (Enlargement l.j l.φ P T))
    {A : Subcomplex X} {B : Subcomplex Y} (hb : B.carrier = i '' A.carrier)
    {z : Hrel A.carrier (n+1)} {w : Hrel B.carrier (n+1)}
    (hd : PDSpec.pairDegreeOne (X := TopCat.of X) (Y := TopCat.of Y) (TopCat.ofHom i) z w)
    {side : Bool} (hz : zeroAt A z (r c) side false) : zeroAt B w c side false := by
  obtain ⟨R,T,hr,ht,x,u,hx,hu,C,D,U,P,Q,E,f,hf,hsimple⟩ := hz
  have ex := projected (r c) x.val u hu
  have hj : (down c).comp l.j = i.comp (down (r c)) := ContinuousMap.ext l.proj_j
  simp only [PreconnectedSpace.connectedComponent_eq_univ,Set.compl_univ,Set.union_empty] at hr ht
  let S := emptySubcomplex Y
  have hs : S.carrier = ∅ := emptySubcomplex_carrier
  obtain ⟨p⟩ := enlarge (if side then R else T) (if side then B else S)
    (by cases side <;> simp [hr,ht,hs,hb]) C P
  obtain ⟨q⟩ := enlarge (if side then T else R) (if side then S else B)
    (by cases side <;> simp [hr,ht,hs,hb]) D Q
  obtain ⟨V,F,g,hg,hg'⟩ := transport_matrix p q (E := E) (w := u) hf hsimple
  obtain ⟨hi,a,d,ha,hd,had⟩ := hd
  have mt : Set.MapsTo i A.carrier B.carrier := hi
  have hd' : send mt a = d := Subtype.ext had
  refine ⟨B,S,by simp [PreconnectedSpace.connectedComponent_eq_univ],
    by simp [hs,PreconnectedSpace.connectedComponent_eq_univ],send mt x,push l.j _ u,
    (send_eq mt (hx.trans ha.symm)).trans ?_,?_,p.target,q.target,V,p.model,q.model,F,g,hg,hg'⟩
  · rw [hd',hd]
  · change DualCells.supported _ (absPush i _ x.val - absPush (down c) _ (absPush l.j _ u))
    rw [ex,← abs_comp l.j (down c),hj,abs_comp,sub_self]
    simp [DualCells.supported]

end IndexGeometry.TOP08.TubeTarget.Cap

namespace IndexGeometry.TOP08.TubeTarget
open P202.Cellular P202.Topology.MappingCylinder SmoothPDSpec
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- Transport along the actual whisker expansion, with the given boundary
subcomplex and the coefficient identification induced by its collapse. -/
theorem transport : TubeTargetSpec.statement := by
  intro ext X _ _ _ _ A k hk z hz m _ x f hx hX hb hf
  let := Cells.cwStructure f hf
  intro fin B hB
  have := cylinderConnected f
  obtain ⟨hi,hr,hc,hπ,ri,slide⟩ := simple_expansion f hf hX hb.choose ext fin
  obtain ⟨e,w,he,hw,hw',ho,hpair,hm⟩ :=
    finite_expansion (n := 2*k) A B (top f) (retract f) ri hB slide (by omega) z hz.1
  refine ⟨hi,hr,hc,hπ,ri,slide,e,w,he,hw,hw',ho,?_,hm⟩
  have caps (side : Bool) (oldCap : zeroCap A z side) : zeroCap B w side := by
    intro c
    obtain ⟨l,hl⟩ := Models.enlarge ext m x hx hX hb hf fin c
    exact Cap.zero_at l hl hB hw (oldCap (retract f c))
  exact ⟨hpair,caps true hz.2.1,caps false hz.2.2⟩

end IndexGeometry.TOP08.TubeTarget
