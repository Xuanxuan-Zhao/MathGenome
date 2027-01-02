import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedSimplicialModel
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RealizationPushoutComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SingularCounitInjectivity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension
import Mathlib.Topology.Homotopy.TopCat.ToSSet
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SphereComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Cellular
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_7
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory Limits HomotopicalAlgebra SSet MonoidalCategory CartesianMonoidalCategory
open scoped ContinuousMap Simplicial unitInterval SSet.modelCategoryQuillen
namespace IndexGeometry.TOP08.SphereComparison
open Ordered SphereSpec P202.Cellular JointTopology.Homotopy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

theorem evaluation : Evaluation := by
  intro r
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (show r.val - 1 ≠ 0 by have := r.property; omega)
  have hc : Nonempty (CWStructure (TOP05.Spaces.sphere (r.val-1)).space) := by
    rw [hn]
    exact ⟨(C4_7.sphereCells (r := n) (Homeomorph.refl _)).choose⟩
  let := hc.some
  let : CWStructure (BallBoundary r) := P202.Topology.UniverseLift.cwStructure
  obtain ⟨⟨c⟩, hw⟩ := TOP05.Cellular.singularCounit.1 (TopCat.of (BallBoundary r))
  exact @C2_3.whitehead _ _ _ _ c (inferInstanceAs (CWStructure (BallBoundary r))) _ hw

variable {B L : Base} {E F TargetSpace : TopCat.{1}}

private theorem liftSmall {p : E ⟶ TargetSpace} (hp : HLP p) {X : Type} [TopologicalSpace X]
    (a : C(X,E)) (h : C(I × X,TargetSpace)) (w : ∀ x, p (a x) = h (0,x)) :
    ∃ k : C(I × X,E), (∀ x, k (0,x) = a x) ∧ ∀ z, p (k z) = h z := by
  obtain ⟨k,hk,he⟩ := hp (ULift.{1} X) ⟨fun x => a x.down, by fun_prop⟩
    ⟨fun z => h (z.1,z.2.down), by fun_prop⟩ (fun x => w x.down)
  exact ⟨⟨fun z => k (z.1,ULift.up z.2), by fun_prop⟩, fun x => hk (.up x),
    fun z => he (z.1,.up z.2)⟩

open KTheoryFoundations.Homotopy.SingularPathPullback
open private HornBody hornDepth hornDepth_nonneg hornDepth_le_one hornDepth_continuous
  hornDepth_horn exists_hornRetraction hornRetraction hornRetraction_at_depth
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SingularPathPullback

theorem singularFibration {p : E ⟶ TargetSpace} (hp : HLP p) :
    Fibration (TopCat.toSSet.map p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro U V l hl
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hl
  obtain ⟨n, ⟨i⟩⟩ := hl
  apply (sSetTopAdj.hasLiftingProperty_iff _ _).mp
  constructor
  intro a f sq
  let D := |(Δ[n+1] : Base)|
  let e : D ≃ₜ HornBody n := SimplexCategory.toTopHomeo ⦋n+1⦌
  let d : C(HornBody n,I) :=
    ⟨fun x => ⟨hornDepth i x, hornDepth_nonneg i x, hornDepth_le_one i x⟩,
      (hornDepth_continuous i).subtype_mk _⟩
  obtain ⟨r,hr,hrd⟩ := exists_hornRetraction.{1} i
  let h : C(I × HornBody n,TargetSpace) := ⟨fun z => f (e.symm (hornRetraction i z)), by fun_prop⟩
  obtain ⟨k,hk,he⟩ := liftSmall hp (a.hom.comp r) h (by
    intro x
    change p (a (r x)) = f (e.symm (hornRetraction i (0,x)))
    rw [← hr x, e.symm_apply_apply]
    exact (ConcreteCategory.congr_hom sq.w (r x)))
  let v : D ⟶ E := TopCat.ofHom ⟨fun x => k (d (e x),e x), by fun_prop⟩
  refine CommSq.HasLift.mk' {l := v, fac_left := ?_, fac_right := ?_}
  · apply TopCat.hom_ext
    ext y
    let x := e (SSet.toTop.map (Λ[n+1,i]).ι y)
    have hx : d x = 0 := Subtype.ext (hornDepth_horn i y)
    change k (d x,x) = a y
    rw [hx,hk]
    exact congrArg a (hrd y)
  · apply TopCat.hom_ext
    ext x
    change p (k (d (e x),e x)) = f x
    rw [he]
    change f (e.symm (hornRetraction i (d (e x),e x))) = f x
    rw [show hornRetraction i (d (e x),e x) = e x from hornRetraction_at_depth i (e x),
      e.symm_apply_apply]

theorem horns : Horns := by
  intro B E p hp
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact SSet.modelCategoryQuillen.J.rlp.of_isPullback
    (IsPullback.of_hasPullback (sSetTopAdj.unit.app B) (TopCat.toSSet.map p)).flip
    ((SSet.modelCategoryQuillen.fibration_iff _).mp (singularFibration hp))

theorem singularSame {X Y : TopCat.{1}} (h : X ≃ₕ Y) :
    SameType (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y) := by
  let f : X ⟶ Y := TopCat.ofHom h.toFun
  let g : Y ⟶ X := TopCat.ofHom h.invFun
  refine ⟨TopCat.toSSet.map f, TopCat.toSSet.map g, ?_, ?_⟩
  · rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_id]
    let H : TopCat.Homotopy (f ≫ g) (𝟙 X) := h.left_inv.some
    exact ⟨H.toSSet⟩
  · rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_id]
    let H : TopCat.Homotopy (g ≫ f) (𝟙 Y) := h.right_inv.some
    exact ⟨H.toSSet⟩

abbrev FibreAt (p : E ⟶ |B|) (b : Δ[0] ⟶ B) :=
  TopCat.of {x : E // p x = SSet.toTop.map b default}

def fibreIncl (p : E ⟶ |B|) (b : Δ[0] ⟶ B) : FibreAt p b ⟶ E :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

lemma vertexIso (p : E ⟶ |B|) (b : Δ[0] ⟶ B) :
    ∃ i : TopCat.toSSet.obj (FibreAt p b) ≅ pullback b (SphereSpec.proj p),
      i.hom ≫ pullback.snd b (SphereSpec.proj p) ≫ ev p = TopCat.toSSet.map (fibreIncl p b) := by
  let D := |(Δ[0] : Base)|
  let v := SSet.toTop.map b
  let X := TopCat.of {x : E // p x = v default}
  let a : X ⟶ D := TopCat.ofHom (.const _ default)
  let j : X ⟶ E := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have pb : IsPullback a j v p := by
    refine IsPullback.mk' ?_ ?_ ?_
    · ext x
      exact x.property.symm
    · intro T f g _ w
      apply TopCat.hom_ext
      ext x
      exact (ConcreteCategory.congr_hom w x)
    · intro T f g w
      have hw (x : T) : p (g x) = v default :=
        (ConcreteCategory.congr_hom w x).symm.trans (congrArg v (Subsingleton.elim _ _))
      refine ⟨TopCat.ofHom ⟨fun x => ⟨g x,hw x⟩, g.hom.continuous.subtype_mk _⟩, ?_, rfl⟩
      ext x
      exact Subsingleton.elim _ _
  have dt : IsTerminal D := IsTerminal.ofUniqueHom
    (fun T => TopCat.ofHom (.const _ default)) (by intro T f; ext; exact Subsingleton.elim _ _)
  have st := dt.isTerminalObj TopCat.toSSet D
  let e := st.uniqueUpToIso stdSimplex.isTerminalObj₀
  have eq : e.inv = sSetTopAdj.unit.app Δ[0] := st.hom_ext _ _
  have hs : IsPullback (TopCat.toSSet.map a ≫ e.hom) (TopCat.toSSet.map j)
      (b ≫ sSetTopAdj.unit.app B) (TopCat.toSSet.map p) := by
    apply (TopCat.toSSet.map_isPullback pb).of_iso (.refl _) e (.refl _) (.refl _)
    · simp
    · simp
    · rw [← cancel_epi e.inv, Iso.inv_hom_id_assoc, eq, Iso.refl_hom, Category.comp_id]
      exact (sSetTopAdj.unit.naturality b).symm
    · simp
  refine ⟨hs.isoPullback ≪≫
    (pullbackRightPullbackFstIso (sSetTopAdj.unit.app B) (TopCat.toSSet.map p) b).symm,?_⟩
  unfold SphereSpec.proj ev
  rw [Iso.trans_hom,Iso.symm_hom,Category.assoc,pullbackRightPullbackFstIso_inv_snd_snd,
    hs.isoPullback_hom_snd]
  rfl

theorem fibres : Fibres := by
  intro r B E p hp b
  obtain ⟨i,_⟩ := vertexIso p b
  exact FamilyExtension.Coding.sameTypeOfIso i.symm
    (singularSame (X := FibreAt p b) (Y := TopCat.of (BallBoundary r)) (hp.2 _).some)

variable (p : E ⟶ |B|) (q : F ⟶ |B|) (L : Base)

theorem sample_base (z : |SphereSpec.total p ⊗ L|) :
    p (sample p L z).1 = SSet.toTop.map (fst _ _ ≫ SphereSpec.proj p) z := by
  have w : ev p ≫ TopCat.toSSet.map p =
      SphereSpec.proj p ≫ sSetTopAdj.unit.app B := pullback.condition.symm
  have he : (SSet.toTop.map (fst (SphereSpec.total p) L ≫ ev p) ≫ sSetTopAdj.counit.app E) ≫ p =
      SSet.toTop.map (fst _ _ ≫ SphereSpec.proj p) := by
    rw [Category.assoc, ← sSetTopAdj.counit_naturality p, ← SSet.toTop.map_comp_assoc,
      Category.assoc, w, ← Category.assoc, SSet.toTop.map_comp, Category.assoc,
      sSetTopAdj.left_triangle_components, Category.comp_id]
  exact ConcreteCategory.congr_hom he z

theorem uniqueRepresentative (f : Ordinary p q L) : ∃! g, Represents p q L f g := by
  let a := fst (SphereSpec.total p) L ≫ SphereSpec.proj p
  let v := TopCat.ofHom (f.val.comp (sample p L))
  have w : SSet.toTop.map a ≫ 𝟙 _ = v ≫ q := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    exact (sample_base p L z).symm.trans (f.property _).symm
  have eq := sSetTopAdj.homEquiv_naturality_left_square a (𝟙 _) v q w
  have eq' : a ≫ sSetTopAdj.unit.app B = sSetTopAdj.homEquiv _ F v ≫ TopCat.toSSet.map q := by
    rw [Adjunction.homEquiv_unit, TopCat.toSSet.map_id] at eq
    exact eq
  refine ⟨⟨pullback.lift a _ eq', pullback.lift_fst _ _ _⟩, pullback.lift_snd _ _ _, ?_⟩
  intro g hg
  apply Subtype.ext
  apply pullback.hom_ext
  · exact g.property.trans (pullback.lift_fst _ _ _).symm
  · exact Eq.trans hg (pullback.lift_snd _ _ _).symm

open Opposite
open private cylinderCoordinates realizeCylinder cylinderCoordinates_realizeCylinder
  realizeCylinder_zero realizeCylinder_one realizeCylinder_natural
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SingularCounitInjectivity

variable {X T : Base}
def adj (a : X ⟶ SphereSpec.total q) : |X| ⟶ F :=
  (sSetTopAdj.homEquiv _ _).symm (a ≫ ev q)

lemma adj_natural (a : X ⟶ SphereSpec.total q) (i : T ⟶ X) :
    adj q (i ≫ a) = SSet.toTop.map i ≫ adj q a := by
  unfold adj
  rw [Category.assoc, Adjunction.homEquiv_naturality_left_symm]

lemma adj_ext {a b : X ⟶ SphereSpec.total q} (h : a ≫ SphereSpec.proj q = b ≫ SphereSpec.proj q)
    (e : adj q a = adj q b) : a = b :=
  pullback.hom_ext h ((sSetTopAdj.homEquiv _ _).symm.injective e)

lemma adj_lift (u : X ⟶ B) (v : |X| ⟶ F) (h : ∀ x, q (v x) = SSet.toTop.map u x) :
    ∃ a : X ⟶ SphereSpec.total q, a ≫ SphereSpec.proj q = u ∧ adj q a = v := by
  have w : SSet.toTop.map u ≫ 𝟙 _ = v ≫ q := by
    apply TopCat.hom_ext
    exact ContinuousMap.ext (fun x => (h x).symm)
  have eq := sSetTopAdj.homEquiv_naturality_left_square u (𝟙 _) v q w
  have eq' : u ≫ sSetTopAdj.unit.app B = sSetTopAdj.homEquiv _ F v ≫ TopCat.toSSet.map q := by
    rw [Adjunction.homEquiv_unit, TopCat.toSSet.map_id] at eq
    exact eq
  refine ⟨pullback.lift u _ eq', pullback.lift_fst _ _ _, ?_⟩
  unfold adj ev
  rw [pullback.lift_snd, Equiv.symm_apply_apply]

lemma adj_rep {f : Ordinary p q L} {g : SimplicialMap p q L} (h : Represents p q L f g) :
    adj q g.val = TopCat.ofHom (f.val.comp (sample p L)) := by
  unfold adj
  rw [show g.val ≫ ev q = _ from h, Equiv.symm_apply_apply]

lemma face_range (A : X.Subcomplex) {i : SimplexCategoryᵒᵖ} (z : X.obj i) (hz : z ∈ A.obj i)
    (x : |stdSimplex.obj i.unop|) :
    SSet.toTop.map (yonedaEquiv.symm z) x ∈ Set.range (SSet.toTop.map A.ι) := by
  let a : A.obj i := ⟨z,hz⟩
  let j : stdSimplex.obj i.unop ⟶ (A : Base) := yonedaEquiv.symm a
  refine ⟨SSet.toTop.map j x, ?_⟩
  rw [← TopCat.comp_app, ← SSet.toTop.map_comp, show j ≫ A.ι = yonedaEquiv.symm z from
    yonedaEquiv_symm_comp a A.ι]

variable (A : B.Subcomplex) (K : L.Subcomplex)
local notation "P" => SphereSpec.total p ⊗ L

lemma fixed_simplex {i : SimplexCategoryᵒᵖ} (z : (P).obj i)
    (hz : (SphereSpec.proj p).app i z.1 ∈ A.obj i ∨ z.2 ∈ K.obj i)
    (x : |stdSimplex.obj i.unop|) :
    fixed p L A K (sample p L (SSet.toTop.map (yonedaEquiv.symm z) x)) := by
  rcases hz with hz | hz
  · left
    rw [sample_base, ← TopCat.comp_app, ← SSet.toTop.map_comp, yonedaEquiv_symm_comp]
    exact face_range A _ hz x
  · right
    change SSet.toTop.map (snd (SphereSpec.total p) L) (SSet.toTop.map (yonedaEquiv.symm z) x) ∈ _
    rw [← TopCat.comp_app, ← SSet.toTop.map_comp, yonedaEquiv_symm_comp]
    exact face_range K _ hz x

def OnFace (y : |P|) : Prop :=
  ∃ (i : SimplexCategoryᵒᵖ) (z : (P).obj i),
    ((SphereSpec.proj p).app i z.1 ∈ A.obj i ∨ z.2 ∈ K.obj i) ∧
    ∃ x, SSet.toTop.map (SSet.yonedaEquiv.symm z) x = y

def RealRel (g j : SimplicialMap p q L) : Prop :=
  ∃ H : (adj q g.val).hom.Homotopy (adj q j.val).hom,
    (∀ z, q (H z) = p (sample p L z.2).1) ∧
    ∀ t y, OnFace p L A K y → H (t,y) = adj q g.val y

lemma fromReal {g j : SimplicialMap p q L}
    (w : RealRel p q L A K g j) : simRel p q L A K g j := by
  obtain ⟨H,Hq,Hrel⟩ := w
  let c := cylinderCoordinates (P)
  let v : |(P) ⊗ Δ[1]| ⟶ F := TopCat.ofHom
    ⟨fun x => H ((c x).1, (c x).2), by fun_prop⟩
  obtain ⟨k,hk,ke⟩ := adj_lift q (fst _ _ ≫ g.val ≫ SphereSpec.proj q) v (by
    intro x
    change q (H ((c x).1, (c x).2)) = _
    rw [Hq, g.property, SSet.toTop.map_comp, TopCat.comp_app]
    exact sample_base p L _)
  refine ⟨k, ?_, ?_, hk, ?_⟩
  · apply adj_ext q
    · rw [Category.assoc,hk,ι₀_fst_assoc]
    rw [adj_natural, ke]
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change H ((c (SSet.toTop.map ι₀ x)).1, (c (SSet.toTop.map ι₀ x)).2) = _
    have ec : c (SSet.toTop.map ι₀ x) = (0,x) := by
      rw [← realizeCylinder_zero]
      exact cylinderCoordinates_realizeCylinder _ _
    rw [ec]
    exact H.apply_zero _
  · apply adj_ext q
    · rw [Category.assoc,hk,ι₁_fst_assoc,g.property,j.property]
    rw [adj_natural, ke]
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change H ((c (SSet.toTop.map ι₁ x)).1, (c (SSet.toTop.map ι₁ x)).2) = _
    have ec : c (SSet.toTop.map ι₁ x) = (1,x) := by
      rw [← realizeCylinder_one]
      exact cylinderCoordinates_realizeCylinder _ _
    rw [ec]
    exact H.apply_one _
  · intro i z t hz
    let a : stdSimplex.obj i.unop ⟶ (P) ⊗ Δ[1] := yonedaEquiv.symm (z,t)
    have eq : a ≫ k = a ≫ fst _ _ ≫ g.val := by
      apply adj_ext q
      · simp only [Category.assoc,hk]
      rw [adj_natural,ke,adj_natural,adj_natural]
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro x
      apply Hrel
      change OnFace p L A K (SSet.toTop.map (fst (P) Δ[1]) (SSet.toTop.map a x))
      rw [← TopCat.comp_app, ← SSet.toTop.map_comp,
        show a ≫ fst _ _ = yonedaEquiv.symm z from yonedaEquiv_symm_comp (n := i.unop) (z,t) (fst (P) Δ[1])]
      exact ⟨i,z,hz,x,rfl⟩
    unfold a at eq
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp] at eq
    exact SSet.yonedaEquiv.symm.injective eq

lemma fromOrdinary {f h : Ordinary p q L} {g j : SimplicialMap p q L}
    (hg : Represents p q L f g) (hj : Represents p q L h j)
    (w : topRel p q L A K f h) : simRel p q L A K g j := by
  obtain ⟨H,Hq,Hrel⟩ := w
  apply fromReal
  unfold RealRel
  rw [adj_rep p q L hg, adj_rep p q L hj]
  let G : (f.val.comp (sample p L)).Homotopy (h.val.comp (sample p L)) :=
    { toContinuousMap := ⟨fun x => H (x.1, sample p L x.2), by fun_prop⟩
      map_zero_left := fun x => H.apply_zero _
      map_one_left := fun x => H.apply_one _ }
  refine ⟨G,fun x => Hq _,?_⟩
  rintro t y ⟨i,z,hz,x,rfl⟩
  exact Hrel t _ (fixed_simplex p L A K z hz x)

lemma adj_base (a : X ⟶ SphereSpec.total q) :
    adj q a ≫ q = SSet.toTop.map (a ≫ SphereSpec.proj q) := by
  have w : ev q ≫ TopCat.toSSet.map q =
      SphereSpec.proj q ≫ sSetTopAdj.unit.app B := pullback.condition.symm
  unfold adj
  rw [Adjunction.homEquiv_counit, Category.assoc, ← sSetTopAdj.counit_naturality q,
    ← SSet.toTop.map_comp_assoc, Category.assoc,w,← Category.assoc,SSet.toTop.map_comp,
    Category.assoc,sSetTopAdj.left_triangle_components,Category.comp_id]

lemma toReal {g j : SimplicialMap p q L}
    (w : simRel p q L A K g j) : RealRel p q L A K g j := by
  obtain ⟨k,h₀,h₁,hq,hr⟩ := w
  let G : (adj q g.val).hom.Homotopy (adj q j.val).hom :=
    { toContinuousMap := (adj q k).hom.comp (realizeCylinder (P))
      map_zero_left := by
        intro x
        change adj q k (realizeCylinder (P) (0,x)) = _
        rw [realizeCylinder_zero,← TopCat.comp_app,← adj_natural,h₀]
      map_one_left := by
        intro x
        change adj q k (realizeCylinder (P) (1,x)) = _
        rw [realizeCylinder_one,← TopCat.comp_app,← adj_natural,h₁]
        }
  have projC (x : I × |P|) :
      SSet.toTop.map (fst (P) Δ[1]) (realizeCylinder (P) x) = x.2 :=
    congrArg Prod.snd (cylinderCoordinates_realizeCylinder (P) x)
  refine ⟨G,?_,?_⟩
  · intro z
    change q (adj q k (realizeCylinder (P) z)) = _
    rw [← TopCat.comp_app,adj_base,hq,g.property,SSet.toTop.map_comp,
      TopCat.comp_app,projC,sample_base]
  · rintro t y ⟨i,z,hz,x,rfl⟩
    let a : stdSimplex.obj i.unop ⟶ (P) := SSet.yonedaEquiv.symm z
    have eq : a ▷ Δ[1] ≫ k = a ▷ Δ[1] ≫ fst _ _ ≫ g.val := by
      apply NatTrans.ext; funext m
      apply ConcreteCategory.hom_ext
      rintro ⟨u,v⟩
      refine hr m (a.app m u) v ?_
      rcases hz with hz|hz
      · left
        have h := A.map (stdSimplex.objEquiv u).op hz
        change B.map (stdSimplex.objEquiv u).op ((SphereSpec.proj p).app i z.1) ∈ A.obj m at h
        rw [← NatTrans.naturality_apply] at h
        exact h
      · right
        exact K.map (stdSimplex.objEquiv u).op hz
    change adj q k (realizeCylinder (P) (t,SSet.toTop.map a x)) = _
    rw [← realizeCylinder_natural a (t,x), ← TopCat.comp_app,← adj_natural,eq,
      adj_natural,TopCat.comp_app,realizeCylinder_natural,adj_natural,TopCat.comp_app,projC]

theorem relativeAdjunction (g j : SimplicialMap p q L) :
    simRel p q L A K g j ↔ RealRel p q L A K g j :=
  ⟨toReal p q L A K, fromReal p q L A K⟩


section Lifting
variable {U V : Type 1} [TopologicalSpace U] [TopologicalSpace V]

/-- Compress each track into its first d(x) units of time. Continuity at
zero duration follows by projecting a closed relation along a compact interval. -/
lemma compress (d : C(U,I)) (h : C(I × U,V))
    (hc : ∀ x, d x = 0 → ∀ t, h (t,x) = h (0,x)) :
    ∃ k : C(I × U,V), ∀ t x, k (t * d x,x) = h (t,x) := by
  let R (t : I) (z : I × U) := (t : ℝ) * (d z.2 : ℝ) = min (z.1 : ℝ) (d z.2 : ℝ)
  have ex (z : I × U) : ∃ t, R t z := by
    by_cases e : (z.1 : ℝ) < (d z.2 : ℝ)
    · have hd := lt_of_le_of_lt z.1.property.1 e
      exact ⟨⟨(z.1 : ℝ) / d z.2, div_nonneg z.1.property.1 hd.le,
        (div_le_one hd).mpr e.le⟩, (div_mul_cancel₀ _ hd.ne').trans (min_eq_left e.le).symm⟩
    · refine ⟨1, ?_⟩
      simp [R, min_eq_right (le_of_not_gt e)]
  choose f hf using ex
  have uniq (z : I × U) (t : I) (ht : R t z) : h (f z,z.2) = h (t,z.2) := by
    by_cases e : d z.2 = 0
    · exact (hc _ e _).trans (hc _ e _).symm
    have hn : (d z.2 : ℝ) ≠ 0 := fun w => e (Subtype.ext w)
    rw [show f z = t from Subtype.ext (mul_right_cancel₀ hn ((hf z).trans ht.symm))]
  have cont : Continuous (fun z => h (f z,z.2)) := by
    rw [continuous_iff_isClosed]
    intro s hs
    let D : Set (I × (I × U)) := {a | R a.1 a.2} ∩ {a | h (a.1,a.2.2) ∈ s}
    have hd : IsClosed D := by
      refine IsClosed.inter ?_ (hs.preimage (show Continuous (fun a : I × (I × U) =>
        h (a.1,a.2.2)) by fun_prop))
      unfold R
      apply isClosed_eq <;> fun_prop
    have he : (fun z => h (f z,z.2)) ⁻¹' s = Prod.snd '' D := by
      ext z
      constructor
      · exact fun hz => ⟨(f z,z),⟨hf z,hz⟩,rfl⟩
      · rintro ⟨⟨t,z⟩,⟨ht,hs'⟩,rfl⟩
        change h (f z,z.2) ∈ s
        rw [uniq z t ht]
        exact hs'
    rw [he]
    exact isClosedMap_snd_of_compactSpace D hd
  refine ⟨⟨_,cont⟩, fun t x => uniq _ t ?_⟩
  exact (min_eq_left (mul_le_of_le_one_left (d x).property.1 t.property.2)).symm

theorem liftStationary {r : E ⟶ TargetSpace} (hr : HLP r)
    (d : C(U,I)) (a : C(U,E)) (h : C(I × U,TargetSpace))
    (ha : ∀ x, r (a x) = h (0,x))
    (hc : ∀ x, d x = 0 → ∀ t, h (t,x) = h (0,x)) :
    ∃ k : C(I × U,E), (∀ x, k (0,x) = a x) ∧ (∀ z, r (k z) = h z) ∧
      ∀ x, d x = 0 → ∀ t, k (t,x) = a x := by
  obtain ⟨b,hb⟩ := compress d h hc
  obtain ⟨l,hl,he⟩ := hr U a b (by intro x; simpa using (ha x).trans (hb 0 x).symm)
  refine ⟨⟨fun z => l (z.1 * d z.2,z.2), by fun_prop⟩, ?_, ?_, ?_⟩
  · intro x
    change l (0 * d x,x) = _
    rw [zero_mul,hl]
  · rintro ⟨t,x⟩
    exact (he _).trans (hb t x)
  · intro x hx t
    change l (t * d x,x) = _
    rw [hx,mul_zero,hl]
end Lifting

open Convexity
lemma diskContraction {n : SimplexCategory} (x : |(stdSimplex.obj n : Base)|) :
    let D := |(stdSimplex.obj n : Base)|
    ∃ (d : C(D,I)) (H : C(I × D,D)), d x = 0 ∧ (∀ z, d z = 0 → z = x) ∧
      (∀ z, H (0,z) = x) ∧ (∀ z, H (1,z) = z) ∧ ∀ t, H (t,x) = x := by
  let D := |(stdSimplex.obj n : Base)|
  let e : D ≃ₜ StdSimplex ℝ (Fin (n.len+1)) := SimplexCategory.toTopHomeo n
  let f : D → Fin (n.len+1) → ℝ := fun z => (e z).weights
  have hf : Continuous f := continuous_pi fun i =>
    (StdSimplex.continuous_weights_apply ℝ i).comp e.continuous
  let d : C(D,I) := ⟨fun z => ⟨min 1 (dist (f z) (f x)),
    le_min zero_le_one dist_nonneg, min_le_left _ _⟩, by fun_prop⟩
  let c (z : I × D) := convexCombPair (R := ℝ) (unitInterval.symm z.1) z.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (e x) (e z.2)
  have hcont : Continuous c := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
    apply continuous_pi
    intro i
    simp only [Function.comp_def, c, unitInterval.coe_symm_eq, StdSimplex.weights_convexCombPair,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul
        ((StdSimplex.continuous_weights_apply ℝ i).comp (e.continuous.comp continuous_snd)))
  refine ⟨d,⟨fun z => e.symm (c z),by fun_prop⟩,?_,?_,?_,?_,?_⟩
  · exact Subtype.ext (by change min 1 (dist (f x) (f x)) = 0; simp)
  · intro z hz
    have z0 : min 1 (dist (f z) (f x)) = 0 := congrArg Subtype.val hz
    have eq : f z = f x := dist_eq_zero.mp (le_antisymm
      ((min_le_iff.mp z0.le).resolve_left (by norm_num)) dist_nonneg)
    have : z = x := e.injective ((StdSimplex.isEmbedding_toFun_comp_weights ℝ _).injective eq)
    exact this
  · intro z; change e.symm (c (0,z)) = x; simp [c]
  · intro z; change e.symm (c (1,z)) = z; simp [c]
  · intro t; change e.symm (c (t,x)) = x; simp [c]

theorem liftThrough (hp : HLP p) {n : SimplexCategory} (b : stdSimplex.obj n ⟶ B)
    (x : |stdSimplex.obj n|) (y : E) (w : p y = SSet.toTop.map b x) :
    ∃ a : stdSimplex.obj n ⟶ SphereSpec.total p, a ≫ SphereSpec.proj p = b ∧ adj p a x = y := by
  let D := |(stdSimplex.obj n : Base)|
  obtain ⟨d,H,dx,hd,h₀,h₁,hx⟩ := diskContraction x
  let h : C(I × D, |B|) := (SSet.toTop.map b).hom.comp H
  obtain ⟨k,hk,he,hc⟩ := liftStationary hp d (.const _ y) h (by
    intro z; simpa [h,h₀] using w) (by
    intro z hz t; rw [hd z hz]; simp [h,hx])
  let v : D ⟶ E := TopCat.ofHom ⟨fun z => k (1,z), by fun_prop⟩
  obtain ⟨a,ha,ea⟩ := adj_lift p b v (by intro z; simpa [v,h,h₁] using he (1,z))
  refine ⟨a,ha,?_⟩
  rw [ea]
  exact hc x dx 1

open KTheoryFoundations.Topology (exists_simplexMap_eq realizationProduct)
open private realizationChart realizationChart_map realizationChart_naturality
  range_realization_subcomplex realizationNormalForm_chart reduceSimplex_reducesTo
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

lemma point_over_subcomplex (a : X ⟶ B) (y : |X|)
    (hy : SSet.toTop.map a y ∈ Set.range (SSet.toTop.map A.ι)) :
    ∃ (n : SimplexCategory) (z : X.obj (op n)), a.app _ z ∈ A.obj _ ∧
      ∃ x, SSet.toTop.map (SSet.yonedaEquiv.symm z) x = y := by
  obtain ⟨n,u,⟨t⟩,rfl⟩ := exists_simplexMap_eq X y
  change SSet.toTop.map a (realizationChart u t) ∈ _ at hy
  rw [realizationChart_naturality] at hy
  have hm := (range_realization_subcomplex A _).mp hy
  rw [realizationNormalForm_chart] at hm
  obtain ⟨m,b,_,c,_,s,_,hst,hab,_⟩ := reduceSimplex_reducesTo (a.app _ u) t
  refine ⟨m,X.map b.op u,?_,SSet.toTopSimplex.inv.app m (ULift.up s),?_⟩
  · rw [NatTrans.naturality_apply,hab]
    exact A.map c.op hm
  · change realizationChart (X.map b.op u) s = realizationChart u t
    rw [realizationChart_map,hst]

theorem onFace_iff (y : |P|) : OnFace p L A K y ↔ fixed p L A K (sample p L y) := by
  constructor
  · rintro ⟨i,z,hz,x,rfl⟩
    exact fixed_simplex p L A K z hz x
  · rintro (h|h)
    · rw [sample_base] at h
      obtain ⟨n,z,hz,w⟩ := point_over_subcomplex A _ y h
      exact ⟨op n,z,.inl hz,w⟩
    · obtain ⟨n,z,hz,w⟩ := point_over_subcomplex K (snd (SphereSpec.total p) L) y h
      exact ⟨op n,z,.inr hz,w⟩

theorem sample_surjective (hp : HLP p) : Function.Surjective (sample p L) := by
  rintro ⟨y,l⟩
  obtain ⟨n,b,t,ht⟩ := exists_simplexMap_eq B (p y)
  let x := SSet.toTopSimplex.inv.app n t
  obtain ⟨a,_,ha⟩ := liftThrough p hp (SSet.yonedaEquiv.symm b) x y ht.symm
  obtain ⟨e,he⟩ := realizationProduct (SphereSpec.total p) L
  obtain ⟨z,hz⟩ := (TopCat.homeoOfIso e).surjective (SSet.toTop.map a x,l)
  change e.hom z = _ at hz
  rw [he] at hz
  have h₂ : SSet.toTop.map (snd (SphereSpec.total p) L) z = l := congrArg Prod.snd hz
  refine ⟨z,Prod.ext ?_ h₂⟩
  have h₁ : SSet.toTop.map (fst (SphereSpec.total p) L) z = SSet.toTop.map a x :=
    congrArg Prod.fst hz
  unfold adj at ha
  rw [Adjunction.homEquiv_counit,SSet.toTop.map_comp,Category.assoc,TopCat.comp_app] at ha
  change (SSet.toTop.map (fst _ _ ≫ ev p) ≫ sSetTopAdj.counit.app E) z = y
  rw [SSet.toTop.map_comp,Category.assoc,TopCat.comp_app,h₁]
  exact ha

open P202Specs.Topology (HasHomotopyInverse)
section Equivalences
variable {U V W : Type 1} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]

lemma inverse_comp {a : C(U,V)} {b : C(V,W)} (ha : HasHomotopyInverse a)
    (hb : HasHomotopyInverse b) : HasHomotopyInverse (b.comp a) := by
  obtain ⟨c,hc,hc'⟩ := ha
  obtain ⟨d,hd,hd'⟩ := hb
  let e : U ≃ₕ V := ⟨a,c,hc,hc'⟩
  let f : V ≃ₕ W := ⟨b,d,hd,hd'⟩
  exact ⟨_,(e.trans f).left_inv,(e.trans f).right_inv⟩

lemma inverse_cancel {a : C(U,V)} {b : C(V,W)} (ha : HasHomotopyInverse a)
    (hab : HasHomotopyInverse (b.comp a)) : HasHomotopyInverse b := by
  obtain ⟨c,hc,hc'⟩ := ha
  obtain ⟨d,hd,hd'⟩ := hab
  refine ⟨a.comp d,?_,hd'⟩
  have h : ((a.comp d).comp b).Homotopic (((a.comp d).comp b).comp (a.comp c)) :=
    .comp (.refl ((a.comp d).comp b)) hc'.symm
  exact h.trans ((ContinuousMap.Homotopic.comp (.refl a) (.comp hd (.refl c))).trans hc')

lemma inverse_cancel_left {a : C(U,V)} {b : C(V,W)} (hb : HasHomotopyInverse b)
    (hab : HasHomotopyInverse (b.comp a)) : HasHomotopyInverse a := by
  obtain ⟨c,hc,hc'⟩ := hb
  obtain ⟨d,hd,hd'⟩ := hab
  refine ⟨d.comp b,hd,?_⟩
  have h : (a.comp (d.comp b)).Homotopic ((c.comp b).comp (a.comp (d.comp b))) :=
    .comp hc.symm (.refl (a.comp (d.comp b)))
  exact h.trans ((ContinuousMap.Homotopic.comp (.refl c) (.comp hd' (.refl b))).trans hc)
end Equivalences

lemma evaluation_of_model {r : Rank} (e : E ≃ₕ BallBoundary r) :
    HasHomotopyInverse (sSetTopAdj.counit.app E).hom := by
  let Y := TopCat.of (BallBoundary r)
  let a : E ⟶ Y := TopCat.ofHom e.toFun
  let b : Y ⟶ E := TopCat.ofHom e.invFun
  have ha : HasHomotopyInverse a.hom := ⟨b.hom,e.left_inv,e.right_inv⟩
  have h : HasHomotopyInverse (SSet.toTop.map (TopCat.toSSet.map a)).hom := by
    refine ⟨(SSet.toTop.map (TopCat.toSSet.map b)).hom,?_,?_⟩
    · have hw := realizedSingularMap_homotopy (f := a ≫ b) (g := 𝟙 E) e.left_inv
      rw [TopCat.toSSet.map_comp,TopCat.toSSet.map_id,SSet.toTop.map_comp,SSet.toTop.map_id] at hw
      exact hw
    · have hw := realizedSingularMap_homotopy (f := b ≫ a) (g := 𝟙 Y) e.right_inv
      rw [TopCat.toSSet.map_comp,TopCat.toSSet.map_id,SSet.toTop.map_comp,SSet.toTop.map_id] at hw
      exact hw
  apply inverse_cancel_left ha
  change HasHomotopyInverse (sSetTopAdj.counit.app E ≫ a).hom
  rw [← sSetTopAdj.counit_naturality a]
  exact inverse_comp h (evaluation r)

abbrev Over (b : T ⟶ B) := pullback b (SphereSpec.proj p)
abbrev OverTop (b : T ⟶ B) := {z : |T| × E // SSet.toTop.map b z.1 = p z.2}

def compareAt (b : T ⟶ B) : C(|Over p b|,OverTop p b) := by
  let a := pullback.fst b (SphereSpec.proj p)
  let j := pullback.snd b (SphereSpec.proj p)
  have h : SSet.toTop.map a ≫ SSet.toTop.map b = adj p j ≫ p := by
    rw [adj_base, ← SSet.toTop.map_comp,pullback.condition]
  exact ⟨fun z => ⟨(SSet.toTop.map a z,adj p j z),ConcreteCategory.congr_hom h z⟩,
    ((SSet.toTop.map a).hom.continuous.prodMk (adj p j).hom.continuous).subtype_mk _⟩

def geoVertex (b : Δ[0] ⟶ B) : FibreAt p b ≃ₜ OverTop p b where
  toFun y := ⟨(default,y.val),y.property.symm⟩
  invFun z := ⟨z.val.2,z.property.symm.trans (congrArg _ (Subsingleton.elim _ _))⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem compareVertex {r : Rank} (hp : Spherical r p) (b : Δ[0] ⟶ B) :
    HasHomotopyInverse (compareAt p b) := by
  obtain ⟨i,hi⟩ := vertexIso p b
  let e := TopCat.homeoOfIso (SSet.toTop.mapIso i)
  let v := geoVertex p b
  have w : (compareAt p b).comp e.toHomotopyEquiv.toFun =
      v.toHomotopyEquiv.toFun.comp (sSetTopAdj.counit.app (FibreAt p b)).hom := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    refine Prod.ext (Subsingleton.elim _ _) ?_
    change adj p (pullback.snd b (SphereSpec.proj p)) (SSet.toTop.map i.hom z) =
      fibreIncl p b (sSetTopAdj.counit.app (FibreAt p b) z)
    rw [← TopCat.comp_app,← adj_natural,adj,Category.assoc,hi,Adjunction.homEquiv_counit,
      sSetTopAdj.counit_naturality,TopCat.comp_app]
    rfl
  apply inverse_cancel (a := e.toHomotopyEquiv.toFun)
    ⟨_,e.toHomotopyEquiv.left_inv,e.toHomotopyEquiv.right_inv⟩
  rw [w]
  exact inverse_comp (evaluation_of_model (E := FibreAt p b) (r := r) (hp.2 _).some)
    ⟨_,v.toHomotopyEquiv.left_inv,v.toHomotopyEquiv.right_inv⟩

def changeOver (b : T ⟶ B) (u : X ⟶ T) : Over p (u ≫ b) ⟶ Over p b :=
  pullback.lift (pullback.fst _ _ ≫ u) (pullback.snd _ _)
    (by rw [Category.assoc,pullback.condition])

def changeTop (b : T ⟶ B) (u : X ⟶ T) : C(OverTop p (u ≫ b),OverTop p b) :=
  ⟨fun z => ⟨(SSet.toTop.map u z.val.1,z.val.2),by
    rw [← TopCat.comp_app, ← SSet.toTop.map_comp]
    exact z.property⟩,by fun_prop⟩

lemma compare_natural (b : T ⟶ B) (u : X ⟶ T) :
    (compareAt p b).comp (SSet.toTop.map (changeOver p b u)).hom =
    (changeTop p b u).comp (compareAt p (u ≫ b)) := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  apply Prod.ext
  · change SSet.toTop.map (pullback.fst b (SphereSpec.proj p)) (SSet.toTop.map (changeOver p b u) z)
      = SSet.toTop.map u (SSet.toTop.map (pullback.fst (u ≫ b) (SphereSpec.proj p)) z)
    rw [← TopCat.comp_app,← TopCat.comp_app,← SSet.toTop.map_comp,← SSet.toTop.map_comp,
      changeOver,pullback.lift_fst]
  · change adj p (pullback.snd b (SphereSpec.proj p)) (SSet.toTop.map (changeOver p b u) z)
      = adj p (pullback.snd (u ≫ b) (SphereSpec.proj p)) z
    rw [← TopCat.comp_app,← adj_natural,changeOver,pullback.lift_snd]

theorem change_anodyne (hp : HLP p) (b : T ⟶ B) (u : X ⟶ T)
    (hu : anodyneExtensions u) :
    HasHomotopyInverse (SSet.toTop.map (changeOver p b u)).hom := by
  have sq : IsPullback (pullback.fst (u ≫ b) (SphereSpec.proj p)) (changeOver p b u)
      u (pullback.fst b (SphereSpec.proj p)) := by
    apply IsPullback.of_bot _ (show changeOver p b u ≫ pullback.fst b (SphereSpec.proj p) =
        pullback.fst _ _ ≫ u from pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback b (SphereSpec.proj p))
    simp only [changeOver,pullback.lift_snd]
    exact IsPullback.of_hasPullback _ _
  have hf : Fibration (pullback.fst b (SphereSpec.proj p)) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    exact SSet.modelCategoryQuillen.J.rlp.of_isPullback
      (IsPullback.of_hasPullback b (SphereSpec.proj p)).flip
      ((SSet.modelCategoryQuillen.fibration_iff _).mp (horns B E p hp))
  exact KTheoryFoundations.Topology.realizationWhitehead _
    (KTheoryFoundations.Homotopy.AnodyneBaseChange.pullback_weakEquivalence hu sq)

def lastPoint (n : ℕ) : (Δ[0] : Base) ⟶ Δ[n] where
  app i := ↾fun _ => stdSimplex.objEquiv.symm (SimplexCategory.const _ _ (Fin.last n))
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro x; rfl

def toLast (n : ℕ) : (Δ[n] : Base) ⊗ Δ[1] ⟶ Δ[n] where
  app m := ↾fun z => stdSimplex.objMk
    { toFun := fun i => if stdSimplex.asOrderHom z.2 i = 0 then stdSimplex.asOrderHom z.1 i else Fin.last n
      monotone' := by
        intro i j h
        have ht := (stdSimplex.asOrderHom z.2).monotone h
        have hx := (stdSimplex.asOrderHom z.1).monotone h
        dsimp only
        by_cases hj : stdSimplex.asOrderHom z.2 j = 0
        · have hi := le_antisymm (ht.trans hj.le) (Fin.zero_le _)
          rw [ite_eq_left hi,ite_eq_left hj]
          exact hx
        · rw [ite_eq_right hj]
          exact Fin.le_last _ }
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro x; rfl

lemma last_anodyne (n : ℕ) : anodyneExtensions (lastPoint n) := by
  have : Mono (lastPoint n) := ⟨fun _ _ _ => stdSimplex.ext₀⟩
  apply FamilyExtension.anodyneOfContraction _ (stdSimplex.isTerminalObj₀.from _) stdSimplex.ext₀
    (toLast n)
  · apply NatTrans.ext
    funext i
    obtain ⟨⟨m⟩⟩ := i
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.stdSimplex.ext
    intro j; rfl
  · rfl
  · apply NatTrans.ext
    funext i
    obtain ⟨⟨m⟩⟩ := i
    apply ConcreteCategory.hom_ext
    rintro ⟨x,t⟩
    apply SSet.stdSimplex.ext
    intro j
    change (if t j = 0 then Fin.last n else Fin.last n) = Fin.last n
    simp

lemma change_top_vertex (hp : HLP p) {n : ℕ} (b : Δ[n] ⟶ B) (u : Δ[0] ⟶ Δ[n]) :
    HasHomotopyInverse (changeTop p b u) := by
  let x := SSet.toTop.map u default
  obtain ⟨d,H,dx,dZero,h₀,h₁,hx⟩ := diskContraction (n := ⦋n⦌) x
  let base : C(OverTop p b, |(Δ[n] : Base)|) := ⟨fun z => z.val.1,by fun_prop⟩
  let j : C(OverTop p b,E) := ⟨fun z => z.val.2,by fun_prop⟩
  let G : C(I × OverTop p b, |(Δ[n] : Base)|) :=
    ⟨fun z => H (unitInterval.symm z.1,base z.2),by fun_prop⟩
  have g₀ (z) : G (0,z) = base z := by simp [G,h₁]
  have g₁ (z) : G (1,z) = x := by simp [G,h₀]
  obtain ⟨k,hk,he,hc⟩ := liftStationary hp (d.comp base) j ((SSet.toTop.map b).hom.comp G)
    (by intro z; change p z.val.2 = SSet.toTop.map b (G (0,z)); rw [g₀]; exact z.property.symm)
    (by
      intro z hz t
      have eq : base z = x := by
        change d (base z) = 0 at hz
        exact dZero _ hz
      simp [G,eq,hx])
  have e (t : I) (z : OverTop p b) : p (k (t,z)) = SSet.toTop.map b (G (t,z)) := he _
  let r : C(OverTop p b, OverTop p (u ≫ b)) := ⟨fun z => ⟨(default,k (1,z)),by
    rw [SSet.toTop.map_comp,TopCat.comp_app,e,g₁]⟩,by fun_prop⟩
  refine ⟨r,?_,ContinuousMap.Homotopic.symm ?_⟩
  · have eq : r.comp (changeTop p b u) = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      refine Prod.ext (Subsingleton.elim _ _) ?_
      have hw : base (changeTop p b u z) = x :=
        congrArg (SSet.toTop.map u) (Subsingleton.elim z.val.1 default)
      exact hc _ (by rw [ContinuousMap.comp_apply,hw,dx]) 1
    rw [eq]
  · refine ⟨{ toContinuousMap := ⟨fun z => ⟨(G z,k z),(he z).symm⟩,by fun_prop⟩
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro z
      exact Subtype.ext (Prod.ext (g₀ z) (hk z))
    · intro z
      exact Subtype.ext (Prod.ext (g₁ z) rfl)

theorem compareSimplex {r : Rank} (hp : Spherical r p) {n : ℕ} (b : Δ[n] ⟶ B) :
    HasHomotopyInverse (compareAt p b) := by
  apply inverse_cancel (change_anodyne p hp.1 b _ (last_anodyne n))
  rw [compare_natural]
  exact inverse_comp (compareVertex p hp _) (change_top_vertex p hp.1 b _)

open KTheoryFoundations.RealizationPushoutSpec (ClosedCofibration HasHomotopyExtension)
open private thinRealizationMap_closedCofibration
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedSimplicialModel

section Cylinder
variable {Y Z : TopCat.{1}}

/-- A retraction to the bottom and the tracks on the subspace. -/
structure RetractsOntoTracks (j : Y ⟶ Z) where
  R : C(I × Z,I × Z)
  start : ∀ z, R (0,z) = (0,z)
  fixed : ∀ t y, R (t,j y) = (t,j y)
  lands : ∀ w, (R w).1 = 0 ∨ (R w).2 ∈ Set.range j

lemma retraction_of_hep {j : Y ⟶ Z} (hj : HasHomotopyExtension j) :
    Nonempty (RetractsOntoTracks j) := by
  let W := TopCat.of {w : I × Z // w.1 = 0 ∨ w.2 ∈ Set.range j}
  let a : C(Z,W) := ⟨fun z => ⟨(0,z),.inl rfl⟩,by fun_prop⟩
  let b : C(Y,W) := ⟨fun y => ⟨(1,j y),.inr ⟨y,rfl⟩⟩,by fun_prop⟩
  let G : (a.comp j.hom).Homotopy b :=
    { toContinuousMap := ⟨fun z => ⟨(z.1,j z.2),.inr ⟨_,rfl⟩⟩,by fun_prop⟩
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  obtain ⟨_,H,hH⟩ := hj W a b G
  let incl : C(W,I × Z) := ⟨Subtype.val,continuous_subtype_val⟩
  refine ⟨⟨incl.comp H.toContinuousMap,fun z => congrArg incl (H.apply_zero z),
    fun t y => congrArg incl (hH t y),?_⟩⟩
  intro w
  exact (show ∀ z : {w : I × Z // w.1 = 0 ∨ w.2 ∈ Set.range j},
    z.val.1 = 0 ∨ z.val.2 ∈ Set.range j from fun z => z.property) (H w)

lemma zero_set_of_cofibration {j : Y ⟶ Z} (hj : ClosedCofibration j) :
    ∃ d : C(Z,I), ∀ z, d z = 0 ↔ z ∈ Set.range j := by
  obtain ⟨r⟩ := retraction_of_hep hj.2
  let v : C(Z,C(I,I)) := ContinuousMap.curry
    ⟨fun z => (r.R (z.2,z.1)).1,by fun_prop⟩
  let d : C(Z,I) := ⟨fun z => ⟨min 1 (dist (v z) (ContinuousMap.id I)),
    le_min zero_le_one dist_nonneg,min_le_left _ _⟩,by fun_prop⟩
  refine ⟨d,fun z => ?_⟩
  constructor
  · intro h
    have dz : min 1 (dist (v z) (ContinuousMap.id I)) = 0 := congrArg Subtype.val h
    have hv : v z = ContinuousMap.id I := dist_eq_zero.mp
      (le_antisymm ((min_le_iff.mp dz.le).resolve_left (by norm_num)) dist_nonneg)
    let f : I → Z := fun t => (r.R (t,z)).2
    have hi : Set.Ioi (0 : I) ⊆ f ⁻¹' Set.range j := by
      intro t ht
      refine (r.lands (t,z)).resolve_left ?_
      have e : (r.R (t,z)).1 = t := DFunLike.congr_fun hv t
      exact fun h₀ => (ne_of_gt ht) (e.symm.trans h₀)
    have hcl := closure_minimal hi (hj.1.isClosed_range.preimage (show Continuous f by
      unfold f; fun_prop))
    rw [closure_Ioi' (show (Set.Ioi (0 : I)).Nonempty from ⟨1,by change (0 : ℝ) < 1; norm_num⟩)] at hcl
    have h₀ : (r.R (0,z)).2 ∈ Set.range j := hcl (Set.self_mem_Ici)
    rwa [r.start] at h₀
  · rintro ⟨y,rfl⟩
    have e : v (j y) = ContinuousMap.id I := by
      apply ContinuousMap.ext; intro t
      exact congrArg Prod.fst (r.fixed t y)
    apply Subtype.ext
    change min 1 (dist (v (j y)) (ContinuousMap.id I)) = 0
    simp [e]

lemma hep_of_retraction {j : Y ⟶ Z} (hj : Topology.IsClosedEmbedding j)
    (r : RetractsOntoTracks j) : HasHomotopyExtension j := by
  classical
  intro W f g H
  let F (w : I × Z) := if h : w.2 ∈ Set.range j then H (w.1,h.choose) else f w.2
  have F₀ (z : Z) : F (0,z) = f z := by
    unfold F
    split
    · rename_i h
      rw [H.apply_zero]
      exact congrArg f h.choose_spec
    · rfl
  have F₁ (t : I) (y : Y) : F (t,j y) = H (t,y) := by
    have h : j y ∈ Set.range j := ⟨y,rfl⟩
    dsimp [F]
    rw [dite_eq_left h, hj.injective h.choose_spec]
  have cf : Continuous (F ∘ r.R) := by
    rw [continuous_iff_isClosed]
    intro s hs
    let a : Z → I × Z := fun z => (0,z)
    let b : I × Y → I × Z := Prod.map id j
    have hb : Topology.IsClosedEmbedding b := Topology.IsClosedEmbedding.id.prodMap hj
    have eq : (F ∘ r.R) ⁻¹' s = r.R ⁻¹' (a '' (f ⁻¹' s) ∪ b '' (H ⁻¹' s)) := by
      ext w
      change F (r.R w) ∈ s ↔ r.R w ∈ (a '' (f ⁻¹' s) ∪ b '' (H ⁻¹' s))
      have h := r.lands w
      generalize r.R w = u at *
      obtain ⟨t,z⟩ := u
      constructor
      · intro hw
        rcases h with ht|⟨y,hy⟩
        · change t = 0 at ht
          subst t
          rw [F₀] at hw
          exact .inl ⟨z,hw,rfl⟩
        · change j y = z at hy
          subst z
          rw [F₁] at hw
          exact .inr ⟨(t,y),hw,rfl⟩
      · rintro (⟨x,hx,e⟩|⟨⟨u,y⟩,hy,e⟩)
        · rw [← e]; change F (0,x) ∈ s; rw [F₀]; exact hx
        · rw [← e]; change F (u,j y) ∈ s; rw [F₁]; exact hy
    rw [eq]
    exact ((isClosedMap_prodMk_left (0 : I) _ (hs.preimage f.continuous)).union
      (hb.isClosedMap _ (hs.preimage H.continuous))).preimage r.R.continuous
  let k : C(I × Z,W) := ⟨_,cf⟩
  refine ⟨⟨fun z => k (1,z),by fun_prop⟩,
    { toContinuousMap := k
      map_zero_left := fun z => (congrArg F (r.start z)).trans (F₀ z)
      map_one_left := fun _ => rfl },fun t y => ?_⟩
  exact (congrArg F (r.fixed t y)).trans (F₁ t y)

end Cylinder

abbrev overIncl (b : T ⟶ B) (u : X ⟶ T) :
    TopCat.of (OverTop p (u ≫ b)) ⟶ TopCat.of (OverTop p b) :=
  TopCat.ofHom (changeTop p b u)

lemma over_range (b : T ⟶ B) (u : X ⟶ T) (z : OverTop p b) :
    z ∈ Set.range (overIncl p b u) ↔ z.val.1 ∈ Set.range (SSet.toTop.map u) := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.val.1,rfl⟩
  · rintro ⟨x,hx⟩
    refine ⟨⟨(x,z.val.2),?_⟩,Subtype.ext (Prod.ext hx rfl)⟩
    change SSet.toTop.map (u ≫ b) x = p z.val.2
    rw [SSet.toTop.map_comp,TopCat.comp_app,hx]
    exact z.property

theorem over_cofibration (hp : HLP p) (b : T ⟶ B) (u : X ⟶ T) [Mono u] :
    ClosedCofibration (overIncl p b u) := by
  have hu := thinRealizationMap_closedCofibration u
  let j := SSet.toTop.map u
  let Y := OverTop p b
  let a : C(Y,|T|) := ⟨fun z => z.val.1,by fun_prop⟩
  let v : C(Y,E) := ⟨fun z => z.val.2,by fun_prop⟩
  have emb : Topology.IsClosedEmbedding (overIncl p b u) := by
    constructor
    · apply Topology.IsEmbedding.of_comp (overIncl p b u).hom.continuous
        (continuous_subtype_val (p := fun z : |T| × E => SSet.toTop.map b z.1 = p z.2))
      exact (hu.1.isEmbedding.prodMap (Topology.IsEmbedding.id (X := E))).comp
        Topology.IsEmbedding.subtypeVal
    · rw [show Set.range (overIncl p b u) = a ⁻¹' Set.range j from
        Set.ext (over_range p b u)]
      exact hu.1.isClosed_range.preimage a.continuous
  obtain ⟨r⟩ := retraction_of_hep hu.2
  obtain ⟨d,hd⟩ := zero_set_of_cofibration hu
  let h : C(I × Y, |B|) := ⟨fun z => SSet.toTop.map b (r.R (z.1,a z.2)).2,by fun_prop⟩
  obtain ⟨k,hk,he,hc⟩ := liftStationary hp (d.comp a) v h (by
    intro z
    change p z.val.2 = SSet.toTop.map b (r.R (0,a z)).2
    rw [r.start]; exact z.property.symm) (by
    intro z hz t
    obtain ⟨x,hx⟩ := (hd (a z)).mp hz
    change SSet.toTop.map b (r.R (t,a z)).2 = SSet.toTop.map b (r.R (0,a z)).2
    rw [← hx,r.fixed,r.start])
  let R : C(I × Y,I × Y) :=
    ⟨fun z => ((r.R (z.1,a z.2)).1,⟨((r.R (z.1,a z.2)).2,k z),(he z).symm⟩),by fun_prop⟩
  refine ⟨emb,hep_of_retraction emb ?_⟩
  refine ⟨R,?_,?_,?_⟩
  · intro z
    have ht := congrArg Prod.fst (r.start (a z))
    exact Prod.ext ht
      (Subtype.ext (Prod.ext (congrArg Prod.snd (r.start (a z))) (hk z)))
  · intro t z
    have h₀ : d (a (overIncl p b u z)) = 0 := (hd _).mpr ⟨z.val.1,rfl⟩
    have ht := congrArg Prod.fst (r.fixed t z.val.1)
    exact Prod.ext ht
      (Subtype.ext (Prod.ext (congrArg Prod.snd (r.fixed t z.val.1)) (hc _ h₀ t)))
  · intro w
    exact (r.lands (w.1,a w.2)).imp id ((over_range p b u _).mpr)

section Gluing
private abbrev forgetTop := forget TopCat.{1}
lemma closed_pushout {W Y Z V : TopCat.{1}} {a : W ⟶ Y} {b : W ⟶ Z}
    {i : Y ⟶ V} {j : Z ⟶ V}
    (h : IsPushout (forgetTop.map a) (forgetTop.map b) (forgetTop.map i) (forgetTop.map j))
    (hi : IsClosedMap i) (hj : IsClosedMap j) : IsPushout a b i j := by
  have cover (x : V) : (∃ y, i y = x) ∨ ∃ z, j z = x :=
    Types.eq_or_eq_of_isPushout h x
  have eq : a ≫ i = b ≫ j := forgetTop.map_injective h.w
  refine IsPushout.mk' eq ?_ ?_
  · intro T f g hf hg
    apply TopCat.hom_ext; apply ContinuousMap.ext; intro x
    rcases cover x with ⟨y,rfl⟩ | ⟨z,rfl⟩
    · exact ConcreteCategory.congr_hom hf y
    · exact ConcreteCategory.congr_hom hg z
  · intro T f g e
    have ee : forgetTop.map a ≫ forgetTop.map f = forgetTop.map b ≫ forgetTop.map g := by
      rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,e]
    let m := h.desc _ _ ee
    have hm (x : Y) : m (i x) = f x := CategoryTheory.congr_fun (h.inl_desc _ _ ee) x
    have hn (x : Z) : m (j x) = g x := CategoryTheory.congr_fun (h.inr_desc _ _ ee) x
    have cont : Continuous (fun x : V => (m x : T)) := by
      rw [continuous_iff_isClosed]
      intro s hs
      have eq : (fun x : V => (m x : T)) ⁻¹' s = i '' (f ⁻¹' s) ∪ j '' (g ⁻¹' s) := by
        ext x
        constructor
        · intro hx
          change m x ∈ s at hx
          rcases cover x with ⟨y,rfl⟩ | ⟨z,rfl⟩
          · rw [hm] at hx; exact .inl ⟨y,hx,rfl⟩
          · rw [hn] at hx; exact .inr ⟨z,hx,rfl⟩
        · rintro (⟨y,hy,rfl⟩|⟨z,hz,rfl⟩)
          · change m (i y) ∈ s; rw [hm]; exact hy
          · change m (j z) ∈ s; rw [hn]; exact hz
      rw [eq]
      exact (hi _ (hs.preimage f.hom.continuous)).union (hj _ (hs.preimage g.hom.continuous))
    exact ⟨TopCat.ofHom ⟨_,cont⟩,TopCat.hom_ext (ContinuousMap.ext hm),
      TopCat.hom_ext (ContinuousMap.ext hn)⟩

open private interiorRealizationEquiv
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

theorem realization_compact (X : Base) [X.Finite] : CompactSpace |X| := by
  apply isCompact_univ_iff.mp
  have h : (Set.univ : Set |X|) = ⋃ s : X.N, Set.range (realizationChart s.simplex) := by
    symm
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨⟨n⟩,a,⟨t⟩,rfl⟩ := exists_simplexMap_eq X x
    obtain ⟨m,f,_,y,rfl⟩ := X.exists_nonDegenerate a
    exact Set.mem_iUnion.mpr ⟨SSet.N.mk y.val y.property,t.map f, (realizationChart_map f y.val t).symm⟩
  rw [h]
  exact isCompact_iUnion fun s => isCompact_range (realizationChart s.simplex).continuous

lemma realization_T2 (X : Base) : T2Space |X| := by
  let : CWStructure |X| := KTheoryFoundations.Topology.realizationCWStructure X
  exact CWStructure.hausdorff

lemma over_closed (b : T ⟶ B) (u : X ⟶ T) [X.Finite] : IsClosedMap (overIncl p b u) := by
  let := realization_compact X
  let := realization_T2 T
  let := realization_T2 B
  have hc : IsClosed (Set.ofPred (fun z : |X| × E => SSet.toTop.map (u ≫ b) z.1 = p z.2)) :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h := ((SSet.toTop.map u).hom.continuous.isProperMap.prodMap
    (isProperMap_id (X := E))).isClosedMap.comp hc.isClosedEmbedding_subtypeVal.isClosedMap
  intro s hs
  have e : overIncl p b u '' s =
      Subtype.val ⁻¹' ((Prod.map (SSet.toTop.map u) id ∘ Subtype.val) '' s) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,he⟩; exact ⟨x,hx,Subtype.ext he⟩
  rw [e]
  exact (h _ hs).preimage continuous_subtype_val

def overMap {a : X ⟶ B} {b : T ⟶ B} (u : X ⟶ T) (h : u ≫ b = a) :
    Over p a ⟶ Over p b :=
  pullback.lift (pullback.fst _ _ ≫ u) (pullback.snd _ _)
    (by rw [Category.assoc,h,pullback.condition])

def baseMap {a : X ⟶ B} {b : T ⟶ B} (u : X ⟶ T) (h : u ≫ b = a) :
    TopCat.of (OverTop p a) ⟶ TopCat.of (OverTop p b) := by
  subst a
  exact overIncl p b u

abbrev firstOver (a : X ⟶ B) : Over p a ⟶ X := pullback.fst _ _
abbrev firstGeo (a : X ⟶ B) : TopCat.of (OverTop p a) ⟶ |X| :=
  TopCat.ofHom ⟨fun x => x.val.1,by fun_prop⟩

lemma over_square {a : X ⟶ B} {b : T ⟶ B} (u : X ⟶ T) (h : u ≫ b = a) :
    IsPullback (overMap p u h) (firstOver p a) (firstOver p b) u := by
  subst a
  apply IsPullback.flip
  apply IsPullback.of_bot _ (show overMap p u (rfl : u ≫ b = _) ≫ pullback.fst b (SphereSpec.proj p) =
      pullback.fst _ _ ≫ u from pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback b (SphereSpec.proj p))
  simp only [overMap,pullback.lift_snd]
  exact IsPullback.of_hasPullback _ _

lemma geo_square {a : X ⟶ B} {b : T ⟶ B} (u : X ⟶ T) (h : u ≫ b = a) :
    IsPullback (forgetTop.map (baseMap p u h)) (forgetTop.map (firstGeo p a))
      (forgetTop.map (firstGeo p b)) (forgetTop.map (SSet.toTop.map u)) := by
  subst a
  rw [Types.isPullback_iff]
  refine ⟨rfl,?_,?_⟩
  · intro x y e
    exact Subtype.ext (Prod.ext e.2
      (congrArg (fun z : OverTop p b => z.val.2) e.1))
  · intro y x e
    change y.val.1 = SSet.toTop.map u x at e
    refine ⟨⟨(x,y.val.2),?_⟩,Subtype.ext (Prod.ext e.symm rfl),rfl⟩
    change SSet.toTop.map (u ≫ b) x = p _
    rw [SSet.toTop.map_comp,TopCat.comp_app,← e]
    exact y.property

abbrev cmp (b : T ⟶ B) : |Over p b| ⟶ TopCat.of (OverTop p b) := TopCat.ofHom (compareAt p b)
lemma cmp_nat {a : X ⟶ B} {b : T ⟶ B} (u : X ⟶ T) (h : u ≫ b = a) :
    SSet.toTop.map (overMap p u h) ≫ cmp p b = cmp p a ≫ baseMap p u h := by
  subst a
  exact TopCat.hom_ext (compare_natural p b u)

lemma geo_first {a : X ⟶ B} {b : T ⟶ B} (u : X ⟶ T) (h : u ≫ b = a)
    (z : OverTop p a) : (baseMap p u h z).val.1 = SSet.toTop.map u z.val.1 := by
  subst a; rfl

lemma geo_second {a : X ⟶ B} {b : T ⟶ B} (u : X ⟶ T) (h : u ≫ b = a)
    (z : OverTop p a) : (baseMap p u h z).val.2 = z.val.2 := by
  subst a; rfl

theorem compare_pushout (hp : HLP p) {W Y Z V : Base} [Y.Finite] [Z.Finite]
    {i : W ⟶ Y} [Mono i] {j : W ⟶ Z} {l : Y ⟶ V} {k : Z ⟶ V}
    (sq : IsPushout i j l k) (b : V ⟶ B)
    (hw : HasHomotopyInverse (compareAt p (i ≫ l ≫ b)))
    (hy : HasHomotopyInverse (compareAt p (l ≫ b)))
    (hz : HasHomotopyInverse (compareAt p (k ≫ b))) :
    HasHomotopyInverse (compareAt p b) := by
  have ei : i ≫ l ≫ b = i ≫ l ≫ b := rfl
  have ej : j ≫ k ≫ b = i ≫ l ≫ b := (sq.w_assoc b).symm
  have el : l ≫ b = l ≫ b := rfl
  have ek : k ≫ b = k ≫ b := rfl
  have si := over_square p i ei
  have sj := over_square p j ej
  have sl := over_square p l el
  have sk := over_square p k ek
  have s : IsPushout (overMap p i ei) (overMap p j ej) (overMap p l el) (overMap p k ek) := by
    refine ((Adhesive.van_kampen sq _ _ _ _ _ _ _ _ si sj sl.toCommSq sk.toCommSq
      ⟨?_⟩).mpr ⟨sl,sk⟩)
    apply pullback.hom_ext
    · simp only [overMap,Category.assoc,pullback.lift_fst,pullback.lift_fst_assoc,sq.w]
    · simp only [overMap,Category.assoc,pullback.lift_snd]
  have gi := geo_square p i ei
  have gj := geo_square p j ej
  have gl := geo_square p l el
  have gk := geo_square p k ek
  have m : Mono (forgetTop.map (SSet.toTop.map i)) :=
    (mono_iff_injective _).mpr (thinRealizationMap_closedCofibration i).1.injective
  have g : IsPushout (baseMap p i ei) (baseMap p j ej) (baseMap p l el) (baseMap p k ek) := by
    apply closed_pushout _ (over_closed p b l) (over_closed p b k)
    have f := forgetTop.map_isPushout (SSet.toTop.map_isPushout sq)
    refine ((Adhesive.van_kampen f _ _ _ _ _ _ _ _ gi gj gl.toCommSq gk.toCommSq
      ⟨?_⟩).mpr ⟨gl,gk⟩)
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · have w := CategoryTheory.congr_fun f.w (firstGeo p (i ≫ l ≫ b) z)
      change (baseMap p l el (baseMap p i ei z)).val.1 = (baseMap p k ek (baseMap p j ej z)).val.1
      rw [geo_first,geo_first,geo_first,geo_first]
      exact w
    · exact (geo_second p l el _).trans ((geo_second p i ei z).trans
        ((geo_second p k ek _).trans (geo_second p j ej z)).symm)
  have : Mono (overMap p i ei) := si.mono_fst_of_mono
  exact KTheoryFoundations.Topology.realizationPushoutComparison_of_isPushout
    (SSet.toTop.map_isPushout s).flip g.flip (cmp_nat p j ej) (cmp_nat p i ei)
    (cmp_nat p k ek) (cmp_nat p l el) (thinRealizationMap_closedCofibration _)
    (over_cofibration p hp (l ≫ b) i) hw hy hz
end Gluing

section Sums
open private sigmaContinuous sigmaHomotopy realizationSigmaIso realizationSigmaIso_ι
  pullbackCofan pullbackCofan_isColimit dimension_skeleton_eq_top bottomSkeleton_eq
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

variable {J : Type 1} (U : J → Base)
lemma sigma_point (j : J) (x : |U j|) :
    (realizationSigmaIso U).inv (Sigma.mk j x) = SSet.toTop.map (Sigma.ι U j) x := by
  have h := realizationSigmaIso_ι U j
  have e := congrArg (fun f => f ≫ (realizationSigmaIso U).inv) h
  rw [Category.assoc,Iso.hom_inv_id,Category.comp_id] at e
  exact ConcreteCategory.congr_hom e.symm x

def assembleGeo (a : (∐ U) ⟶ B) :
    (Σ j, OverTop p (Sigma.ι U j ≫ a)) → OverTop p a :=
  fun z => overIncl p a (Sigma.ι U z.1) z.2

lemma assemble_embedding (a : (∐ U) ⟶ B) : Topology.IsEmbedding (assembleGeo p U a) := by
  let e : (Σ j, |U j| × E) ≃ₜ |∐ U| × E :=
    Homeomorph.sigmaProdDistrib.symm.trans
      ((TopCat.homeoOfIso (realizationSigmaIso U).symm).prodCongr (Homeomorph.refl _))
  let v : (Σ j, OverTop p (Sigma.ι U j ≫ a)) → Σ j, |U j| × E :=
    Sigma.map id (fun _ => Subtype.val)
  have hv : Topology.IsEmbedding v :=
    (Topology.isEmbedding_sigmaMap Function.injective_id).mpr
      (fun _ => Topology.IsEmbedding.subtypeVal)
  have h : Subtype.val ∘ assembleGeo p U a = e ∘ v := by
    funext z
    obtain ⟨j,z⟩ := z
    exact Prod.ext (sigma_point U j z.val.1).symm rfl
  apply Topology.IsEmbedding.of_comp (continuous_sigma (fun j => (changeTop p a (Sigma.ι U j)).continuous))
    (continuous_subtype_val (p := fun z : |∐ U| × E => SSet.toTop.map a z.1 = p z.2))
  rw [h]
  exact e.isEmbedding.comp hv

def geoSum (a : (∐ U) ⟶ B) : (Σ j, OverTop p (Sigma.ι U j ≫ a)) ≃ₜ OverTop p a := by
  have hs : Function.Surjective (assembleGeo p U a) := by
    intro z
    obtain ⟨⟨j,x⟩,hx⟩ := (TopCat.homeoOfIso (realizationSigmaIso U).symm).surjective z.val.1
    change (realizationSigmaIso U).inv (Sigma.mk j x) = _ at hx
    rw [sigma_point] at hx
    obtain ⟨w,hw⟩ := (over_range p a (Sigma.ι U j) z).mpr ⟨x,hx⟩
    exact ⟨⟨j,w⟩,hw⟩
  exact (Equiv.ofBijective _ ⟨(assemble_embedding p U a).injective,hs⟩).toHomeomorphOfIsInducing
    (assemble_embedding p U a).isInducing

abbrev revOver (a : T ⟶ B) := pullback (SphereSpec.proj p) a
abbrev turnOver (a : T ⟶ B) : revOver p a ≅ Over p a := pullbackSymmetry _ _
abbrev revCompare (a : T ⟶ B) :=
  (compareAt p a).comp (SSet.toTop.map (turnOver p a).hom).hom

def sumIso (a : (∐ U) ⟶ B) :
    (∐ fun j => revOver p (Sigma.ι U j ≫ a)) ≅ revOver p a :=
  (coproductIsCoproduct _).coconePointUniqueUpToIso (pullbackCofan_isColimit (SphereSpec.proj p) a)

lemma sumIso_ι (a : (∐ U) ⟶ B) (j : J) :
    Sigma.ι (fun k => revOver p (Sigma.ι U k ≫ a)) j ≫ (sumIso p U a).hom ≫ (turnOver p a).hom =
    (turnOver p (Sigma.ι U j ≫ a)).hom ≫ changeOver p a (Sigma.ι U j) := by
  rw [← Category.assoc,show Sigma.ι _ j ≫ (sumIso p U a).hom =
      (pullbackCofan (SphereSpec.proj p) a).inj j from
        IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct _)
          (pullbackCofan_isColimit (SphereSpec.proj p) a) ⟨j⟩]
  apply pullback.hom_ext <;> simp [turnOver,changeOver,pullbackCofan]

lemma iso_inverse {Y Z : TopCat.{1}} (e : Y ≅ Z) : HasHomotopyInverse e.hom.hom :=
  ⟨_,(TopCat.homeoOfIso e).toHomotopyEquiv.left_inv,
    (TopCat.homeoOfIso e).toHomotopyEquiv.right_inv⟩

theorem compare_coproduct (a : (∐ U) ⟶ B)
    (ha : ∀ j, HasHomotopyInverse (compareAt p (Sigma.ι U j ≫ a))) :
    HasHomotopyInverse (compareAt p a) := by
  let R (j : J) := revOver p (Sigma.ι U j ≫ a)
  let Y (j : J) := TopCat.of (OverTop p (Sigma.ι U j ≫ a))
  let c (j : J) : C(|R j|,Y j) := revCompare p (Sigma.ι U j ≫ a)
  have hc (j : J) : HasHomotopyInverse (c j) :=
    inverse_comp (iso_inverse (SSet.toTop.mapIso (turnOver p _))) (ha j)
  choose d hl hr using hc
  have hs : HasHomotopyInverse (sigmaContinuous (X := fun j => |R j|) (Y := Y) c) :=
    ⟨sigmaContinuous d,⟨sigmaHomotopy (fun j => (hl j).some)⟩,
      ⟨sigmaHomotopy (fun j => (hr j).some)⟩⟩
  let e := (realizationSigmaIso R).symm ≪≫ SSet.toTop.mapIso (sumIso p U a ≪≫ turnOver p a)
  let g := geoSum p U a
  apply inverse_cancel (iso_inverse e)
  have eq : (compareAt p a).comp e.hom.hom =
      g.toHomotopyEquiv.toFun.comp (sigmaContinuous (X := fun j => |R j|) (Y := Y) c) := by
    apply ContinuousMap.ext
    rintro ⟨j,x⟩
    change compareAt p a (SSet.toTop.map ((sumIso p U a).hom ≫ (turnOver p a).hom)
        ((realizationSigmaIso R).inv (Sigma.mk j x))) =
      changeTop p a (Sigma.ι U j) (revCompare p (Sigma.ι U j ≫ a) x)
    rw [sigma_point,← TopCat.comp_app,← SSet.toTop.map_comp]
    unfold R
    rw [sumIso_ι,SSet.toTop.map_comp,TopCat.comp_app]
    exact DFunLike.congr_fun (compare_natural p a (Sigma.ι U j)) _
  rw [eq]
  exact inverse_comp hs ⟨_,g.toHomotopyEquiv.left_inv,g.toHomotopyEquiv.right_inv⟩

lemma compare_iso (hp : HLP p) (b : T ⟶ B) (u : X ⟶ T) [IsIso u]
    (h : HasHomotopyInverse (compareAt p (u ≫ b))) :
    HasHomotopyInverse (compareAt p b) := by
  have hu : IsIso (changeOver p b u) :=
    (over_square p u (rfl : u ≫ b = _)).isIso_fst_of_isIso
  have hg := (over_cofibration p hp b u).1.isEmbedding
  have sur : Function.Surjective (changeTop p b u) := fun z =>
    (over_range p b u z).mpr ((TopCat.homeoOfIso (SSet.toTop.mapIso (asIso u))).surjective _)
  let e := (Equiv.ofBijective _ ⟨hg.injective,sur⟩).toHomeomorphOfIsInducing hg.isInducing
  apply inverse_cancel (a := (SSet.toTop.map (changeOver p b u)).hom)
    (iso_inverse (asIso (SSet.toTop.map (changeOver p b u))))
  rw [compare_natural]
  exact inverse_comp h ⟨_,e.toHomotopyEquiv.left_inv,e.toHomotopyEquiv.right_inv⟩

lemma compare_bottom (b : T ⟶ B) :
    HasHomotopyInverse (compareAt p ((⊥ : T.Subcomplex).ι ≫ b)) := by
  let a := (⊥ : T.Subcomplex).ι ≫ b
  have empty (x : |((⊥ : T.Subcomplex) : Base)|) : False := by
    obtain ⟨n,u,_,_⟩ := exists_simplexMap_eq _ x
    exact u.property
  let : IsEmpty |Over p a| := ⟨fun x => empty (SSet.toTop.map (firstOver p a) x)⟩
  let : IsEmpty (OverTop p a) := ⟨fun z => empty z.val.1⟩
  let e : |Over p a| ≃ₜ OverTop p a := Homeomorph.empty
  have he : compareAt p a = e.toHomotopyEquiv.toFun :=
    ContinuousMap.ext (fun x => isEmptyElim x)
  change HasHomotopyInverse (compareAt p a)
  rw [he]
  exact ⟨_,e.toHomotopyEquiv.left_inv,e.toHomotopyEquiv.right_inv⟩

open SSet.relativeCellComplexOfMono in
theorem compare_skeleton {r : Rank} (hp : Spherical r p) (n : ℕ)
    (Z : Base) [Z.Finite] (a : Z ⟶ B) :
    HasHomotopyInverse (compareAt p ((Z.skeleton n).ι ≫ a)) := by
  induction n generalizing Z with
  | zero =>
    rw [SSet.skeleton_zero]
    exact compare_bottom p a
  | succ n ih =>
    let k := (⊥ : Z.Subcomplex).ι
    have : Finite (Cell k n) := Finite.of_injective (fun c : Cell k n => c.simplex)
      (fun _ _ h => Cell.ext h)
    let an := (SSet.skeletonOfMono k (n+1)).ι ≫ a
    have H : HasHomotopyInverse (compareAt p an) := by
      apply compare_pushout p hp.1 (isPushout k n).flip
      · apply compare_coproduct
        intro c
        let d : (∂Δ[n] : Base) ⟶ B := c.ιSigmaBoundary ≫ l k n ≫ b k n ≫ an
        have : IsIso (((∂Δ[n] : Base).skeleton n).ι) :=
          (Subfunctor.eq_top_iff_isIso _).mp (dimension_skeleton_eq_top _ n)
        exact compare_iso p hp.1 d _ (ih _ d)
      · apply compare_coproduct
        intro c
        exact compareSimplex p hp _
      · have e : SSet.relativeCellComplexOfMono.r k n ≫ an = (SSet.skeletonOfMono k n).ι ≫ a := by
          rw [← Category.assoc,SSet.Subcomplex.homOfLE_ι]
        rw [e]
        unfold k
        rw [bottomSkeleton_eq]
        exact ih _ _
    unfold an k at H
    rwa [bottomSkeleton_eq] at H

theorem compare_finite {r : Rank} (hp : Spherical r p) [T.Finite] (a : T ⟶ B) :
    HasHomotopyInverse (compareAt p a) := by
  obtain ⟨n,hn⟩ := T.hasDimensionLT_of_finite
  have : IsIso (T.skeleton n).ι :=
    (Subfunctor.eq_top_iff_isIso _).mp (dimension_skeleton_eq_top _ n)
  exact compare_iso p hp.1 a _ (compare_skeleton p hp n T a)
end Sums

section Parameters
abbrev paramBase (B L : Base) : B ⊗ L ⟶ B := fst _ _

def paramIso : (P) ≅ Over p (paramBase B L) where
  hom := pullback.lift (SphereSpec.proj p ▷ L) (fst _ _) (by
    unfold paramBase; rw [whiskerRight_fst])
  inv := CartesianMonoidalCategory.lift (pullback.snd _ _) (pullback.fst _ _ ≫ snd _ _)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc,pullback.lift_fst_assoc,whiskerRight_fst,lift_fst_assoc]
        exact pullback.condition.symm
      · simp
    · simp

lemma finite_product (X Y : Base) [X.Finite] [Y.Finite] :
    ∃ e : |X ⊗ Y| ≃ₜ (|X| × |Y|), ∀ z, e z =
      (SSet.toTop.map (fst X Y) z,SSet.toTop.map (snd X Y) z) := by
  let := realization_compact (X ⊗ Y)
  let := realization_T2 X
  let := realization_T2 Y
  let f : |X ⊗ Y| → |X| × |Y| := fun z =>
    (SSet.toTop.map (fst X Y) z,SSet.toTop.map (snd X Y) z)
  have cf : Continuous f := by unfold f; fun_prop
  obtain ⟨e,he⟩ := realizationProduct X Y
  have hb : Function.Bijective f := by
    constructor
    · intro x y h
      apply (TopCat.homeoOfIso e).injective
      exact (he x).trans (h.trans (he y).symm)
    · intro y
      obtain ⟨x,hx⟩ := (TopCat.homeoOfIso e).surjective y
      exact ⟨x,(he x).symm.trans hx⟩
  let v := Equiv.ofBijective f hb
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := v) cf,fun _ => rfl⟩

variable [B.Finite] [L.Finite]
lemma param_top :
    ∃ e : OverTop p (paramBase B L) ≃ₜ (E × |L|),
      ∀ z, e z = (z.val.2,SSet.toTop.map (snd B L) z.val.1) := by
  obtain ⟨s,hs⟩ := finite_product B L
  have hs₁ (x : |B| × |L|) : SSet.toTop.map (fst B L) (s.symm x) = x.1 :=
    congrArg Prod.fst ((hs (s.symm x)).symm.trans (s.apply_symm_apply x))
  have hs₂ (x : |B| × |L|) : SSet.toTop.map (snd B L) (s.symm x) = x.2 :=
    congrArg Prod.snd ((hs (s.symm x)).symm.trans (s.apply_symm_apply x))
  refine ⟨{ toFun := fun z => (z.val.2,SSet.toTop.map (snd B L) z.val.1)
            invFun := fun z => ⟨(s.symm (p z.1,z.2),z.1),hs₁ _⟩
            left_inv := ?_
            right_inv := fun z => Prod.ext rfl (hs₂ _)
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop },fun _ => rfl⟩
  intro z
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  apply s.injective
  rw [s.apply_symm_apply,hs]
  exact Prod.ext z.property.symm rfl

theorem param_comparison :
    ∃ (e : |P| ≃ₜ |Over p (paramBase B L)|)
      (v : OverTop p (paramBase B L) ≃ₜ (E × |L|)),
    (∀ z, v z = (z.val.2,SSet.toTop.map (snd B L) z.val.1)) ∧
    ∀ z, sample p L z = v (compareAt p (paramBase B L) (e z)) := by
  obtain ⟨v,hv⟩ := param_top p L
  let e := TopCat.homeoOfIso (SSet.toTop.mapIso (paramIso p L))
  refine ⟨e,v,hv,fun z => ?_⟩
  rw [hv]
  apply Prod.ext
  · change (SSet.toTop.map (fst _ _ ≫ ev p) ≫ sSetTopAdj.counit.app E) z =
      adj p (pullback.snd (paramBase B L) (SphereSpec.proj p))
        (SSet.toTop.map (paramIso p L).hom z)
    rw [← TopCat.comp_app,← adj_natural,adj,paramIso]
    simp only [pullback.lift_snd,Adjunction.homEquiv_counit]
    rfl
  · change SSet.toTop.map (snd _ _) z =
      SSet.toTop.map (snd B L) (SSet.toTop.map (pullback.fst (paramBase B L) (SphereSpec.proj p))
        (SSet.toTop.map (paramIso p L).hom z))
    rw [← TopCat.comp_app,← TopCat.comp_app,← SSet.toTop.map_comp,← SSet.toTop.map_comp]
    simp [paramIso]

theorem sample_equivalence {r : Rank} (hp : Spherical r p) :
    HasHomotopyInverse (sample p L) := by
  obtain ⟨e,v,_,h⟩ := param_comparison p L
  have eq : sample p L = v.toHomotopyEquiv.toFun.comp
      ((compareAt p (paramBase B L)).comp e.toHomotopyEquiv.toFun) := ContinuousMap.ext h
  rw [eq]
  exact inverse_comp (inverse_comp ⟨_,e.toHomotopyEquiv.left_inv,e.toHomotopyEquiv.right_inv⟩
    (compare_finite p hp _)) ⟨_,v.toHomotopyEquiv.left_inv,v.toHomotopyEquiv.right_inv⟩

omit [B.Finite] [L.Finite] in
lemma union_range (z : |B ⊗ L|) :
    z ∈ Set.range (SSet.toTop.map (A.unionProd K).ι) ↔
      SSet.toTop.map (fst B L) z ∈ Set.range (SSet.toTop.map A.ι) ∨
      SSet.toTop.map (snd B L) z ∈ Set.range (SSet.toTop.map K.ι) := by
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨n,x,t,rfl⟩ := exists_simplexMap_eq _ w
    let s := SSet.toTopSimplex.inv.app n t
    have eq : SSet.toTop.map (A.unionProd K).ι (KTheoryFoundations.Topology.simplexMap x t) =
        SSet.toTop.map (SSet.yonedaEquiv.symm x.val) s := by
      change SSet.toTop.map (A.unionProd K).ι (SSet.toTop.map (SSet.yonedaEquiv.symm x) s) = _
      rw [← TopCat.comp_app,← SSet.toTop.map_comp,yonedaEquiv_symm_comp]; rfl
    rw [eq]
    rcases (Subcomplex.mem_unionProd_iff A K x.val).mp x.property with h|h
    · right
      rw [← TopCat.comp_app,← SSet.toTop.map_comp,yonedaEquiv_symm_comp]
      exact face_range K _ h s
    · left
      rw [← TopCat.comp_app,← SSet.toTop.map_comp,yonedaEquiv_symm_comp]
      exact face_range A _ h s
  · rintro (h|h)
    · obtain ⟨n,x,hx,s,rfl⟩ := point_over_subcomplex A (fst B L) z h
      exact face_range _ x ((Subcomplex.mem_unionProd_iff A K x).mpr (.inr hx)) s
    · obtain ⟨n,x,hx,s,rfl⟩ := point_over_subcomplex K (snd B L) z h
      exact face_range _ x ((Subcomplex.mem_unionProd_iff A K x).mpr (.inl hx)) s

omit [B.Finite] [L.Finite] in
lemma over_image (a : T ⟶ B) (D : T.Subcomplex) (z : |Over p a|) :
    z ∈ Set.range (SSet.toTop.map (changeOver p a D.ι)) ↔
      SSet.toTop.map (firstOver p a) z ∈ Set.range (SSet.toTop.map D.ι) := by
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨SSet.toTop.map (firstOver p (D.ι ≫ a)) w,?_⟩
    rw [← TopCat.comp_app,← TopCat.comp_app,← SSet.toTop.map_comp,← SSet.toTop.map_comp]
    simp [firstOver,changeOver]
  · intro hz
    obtain ⟨n,x,hx,s,rfl⟩ := point_over_subcomplex D (firstOver p a) z hz
    let d : stdSimplex.obj n ⟶ (D : Base) := SSet.yonedaEquiv.symm ⟨_,hx⟩
    have w : SSet.yonedaEquiv.symm x ≫ firstOver p a = d ≫ D.ι := by
      rw [yonedaEquiv_symm_comp]; unfold d; exact (yonedaEquiv_symm_comp (n := n) (⟨_,hx⟩ : (D : Base).obj (op n)) D.ι).symm
    have sq := over_square p D.ι (rfl : D.ι ≫ a = _)
    refine ⟨SSet.toTop.map (sq.lift _ _ w) s,?_⟩
    rw [← TopCat.comp_app,← SSet.toTop.map_comp]
    exact congrArg (fun f => SSet.toTop.map f s) (sq.lift_fst _ _ _)

omit [B.Finite] [L.Finite] in
theorem fixed_over (v : OverTop p (paramBase B L) ≃ₜ (E × |L|))
    (hv : ∀ z, v z = (z.val.2,SSet.toTop.map (snd B L) z.val.1)) (z) :
    fixed p L A K (v z) ↔ z ∈ Set.range (overIncl p (paramBase B L) (A.unionProd K).ι) := by
  rw [hv,over_range,union_range]
  unfold fixed
  dsimp only
  rw [← z.property]

lemma cofibration_post {X Y Z : TopCat.{1}} {f : X ⟶ Y} (hf : ClosedCofibration f) (e : Y ≅ Z) :
    ClosedCofibration (f ≫ e.hom) := by
  refine ⟨(TopCat.homeoOfIso e).isClosedEmbedding.comp hf.1,?_⟩
  intro W a b H
  obtain ⟨g,G,hG⟩ := hf.2 W (a.comp e.hom.hom) b H
  have he : (a.comp e.hom.hom).comp e.inv.hom = a := by
    ext x; change a (e.hom (e.inv x)) = a x; rw [← TopCat.comp_app,Iso.inv_hom_id]; rfl
  refine ⟨_,(G.compContinuousMap e.inv.hom).cast he rfl,fun t x => ?_⟩
  change G (t,e.inv (e.hom (f x))) = _
  rw [← TopCat.comp_app,Iso.hom_inv_id]; exact hG t x

theorem comparison_faces {r : Rank} (hp : Spherical r p) :
    ∃ (D C : TopCat.{1}) (i : D ⟶ TopCat.of |P|) (j : C ⟶ TopCat.of (E × |L|)) (a : D ⟶ C),
      ClosedCofibration i ∧ ClosedCofibration j ∧ HasHomotopyInverse a.hom ∧
      i ≫ TopCat.ofHom (sample p L) = a ≫ j ∧
      (∀ z, z ∈ Set.range j ↔ fixed p L A K z) ∧
      (∀ z, z ∈ Set.range i ↔ OnFace p L A K z) := by
  obtain ⟨e,v,hv,h⟩ := param_comparison p L
  let b := paramBase B L
  let u := (A.unionProd K).ι
  let i := SSet.toTop.map (changeOver p b u)
  let j := overIncl p b u
  let a := cmp p (u ≫ b)
  let ei := (TopCat.isoOfHomeo e).inv
  let evIso : TopCat.of (OverTop p b) ≅ TopCat.of (E × |L|) := TopCat.isoOfHomeo v
  let ev' := evIso.hom
  have hi : Mono (changeOver p b u) := (over_square p u (rfl : u ≫ b = _)).mono_fst_of_mono
  refine ⟨_,_,i ≫ ei,j ≫ ev',a,?_,?_,compare_finite p hp _,?_,?_,?_⟩
  · exact cofibration_post (thinRealizationMap_closedCofibration _) (TopCat.isoOfHomeo e).symm
  · exact cofibration_post (over_cofibration p hp.1 b u) evIso
  · apply TopCat.hom_ext; apply ContinuousMap.ext; intro x
    change sample p L (e.symm (i x)) = v (changeTop p b u (compareAt p (u ≫ b) x))
    rw [h,e.apply_symm_apply]
    exact congrArg v (DFunLike.congr_fun (compare_natural p b u) x)
  · intro z
    obtain ⟨y,rfl⟩ := v.surjective z
    rw [fixed_over p L A K v hv]
    exact ⟨fun ⟨x,hx⟩ => ⟨x,v.injective hx⟩, fun ⟨x,hx⟩ => ⟨x,congrArg v hx⟩⟩
  · intro z
    rw [onFace_iff,h,fixed_over p L A K v hv,over_range]
    change _ ↔ SSet.toTop.map (firstOver p b) (e z) ∈ Set.range (SSet.toTop.map (A.unionProd K).ι)
    rw [← over_image]
    exact ⟨fun ⟨x,hx⟩ => ⟨x,(e.symm_apply_eq.mp hx)⟩,
      fun ⟨x,hx⟩ => ⟨x,e.symm_apply_eq.mpr hx⟩⟩
end Parameters

section Descent
open P202.Topology.MappingCylinder
open private cylinderBottom_deformation deformation_of_extension
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RealizationPushoutComparison
variable {X₀ Y₀ : Type 1} [TopologicalSpace X₀] [TopologicalSpace Y₀]
  {π : F ⟶ TargetSpace}

lemma liftDeformation (hπ : HLP π) (j : C(X₀,Y₀)) (r : C(Y₀,X₀))
    (H : (ContinuousMap.id Y₀).Homotopy (j.comp r))
    (hr : ∀ x, r (j x) = x) (hH : ∀ t x, H (t,j x) = j x)
    (d : C(Y₀,I)) (hd : ∀ y, d y = 0 ↔ y ∈ Set.range j)
    (g : C(X₀,F)) (b : C(Y₀,TargetSpace)) (hg : ∀ x, π (g x) = b (j x)) :
    ∃ f : C(Y₀,F), (∀ y, π (f y) = b y) ∧ ∀ x, f (j x) = g x := by
  obtain ⟨k,_,he,hc⟩ := liftStationary hπ d (g.comp r) (b.comp H.symm.toContinuousMap)
    (by intro y; change π (g (r y)) = b (H.symm (0,y)); rw [H.symm.apply_zero]; exact hg _)
    (by
      intro y hy t
      obtain ⟨x,rfl⟩ := (hd y).mp hy
      change b (H (unitInterval.symm t,j x)) = b (H (unitInterval.symm 0,j x))
      rw [hH,hH])
  refine ⟨⟨fun y => k (1,y),by fun_prop⟩,fun y => (he (1,y)).trans ?_,fun x => ?_⟩
  · exact congrArg b (H.symm.apply_one y)
  · exact (hc _ ((hd _).mpr ⟨x,rfl⟩) 1).trans (congrArg g (hr x))

theorem descendAbsolute (hπ : HLP π) (s : C(X₀,Y₀)) (hs : HasHomotopyInverse s)
    (g : C(X₀,F)) (b : C(Y₀,TargetSpace)) (hg : ∀ x, π (g x) = b (s x)) :
    ∃ f : C(Y₀,F), (∀ y, π (f y) = b y) ∧
      ∃ H : g.Homotopy (f.comp s), ∀ z, π (H z) = b (s z.2) := by
  obtain ⟨r,H,hr,hH⟩ := cylinderBottom_deformation s hs
  have hd (y : Space s) : height s y = 0 ↔ y ∈ Set.range (bottom s) := by
    constructor
    · induction y using Quot.ind with
      | _ z =>
        rcases z with ⟨x,t⟩ | y
        · change t = 0 → _
          rintro rfl
          exact ⟨x,rfl⟩
        · exact fun h => False.elim (one_ne_zero (show (1 : I) = 0 from h))
    · rintro ⟨x,rfl⟩; rfl
  obtain ⟨k,hk,he⟩ := liftDeformation hπ (bottom s) r H hr hH (height s) hd g
    (b.comp (retract s)) hg
  refine ⟨k.comp (top s),fun y => hk (top s y), { 
            toContinuousMap := ⟨fun z => k (cylinder s (z.2,z.1)),by fun_prop⟩
            map_zero_left := he
            map_one_left := fun x => congrArg k (cylinder_one s x) },?_⟩
  · intro z
    exact hk (cylinder s (z.2,z.1))
end Descent

theorem fixed_eq_of_simRel (hp : HLP p) {f h : Ordinary p q L} {g j : SimplicialMap p q L}
    (hg : Represents p q L f g) (hj : Represents p q L h j)
    (w : simRel p q L A K g j) (z) (hz : fixed p L A K z) : f.val z = h.val z := by
  obtain ⟨x,rfl⟩ := sample_surjective p L hp z
  have hw := toReal p q L A K w
  unfold RealRel at hw
  rw [adj_rep p q L hg,adj_rep p q L hj] at hw
  obtain ⟨H,_,hH⟩ := hw
  exact (hH 1 x ((onFace_iff p L A K x).mpr hz)).symm.trans (H.apply_one x)

lemma over_adj (g : SimplicialMap p q L) (x : |P|) :
    q (adj q g.val x) = p (sample p L x).1 := by
  rw [← TopCat.comp_app,adj_base,g.property,sample_base]

theorem absolute_comparison [B.Finite] [L.Finite] {r : Rank} (hp : Spherical r p)
    (hq : HLP q) (g : SimplicialMap p q L) :
    ∃ (f : Ordinary p q L) (j : SimplicialMap p q L), Represents p q L f j ∧
      simRel p q L ⊥ ⊥ g j := by
  let b : C(E × |L|,|B|) := ⟨fun z => p z.1,by fun_prop⟩
  obtain ⟨f,hf,H,hH⟩ := descendAbsolute hq (sample p L) (sample_equivalence p L hp)
    (adj q g.val).hom b (over_adj p q L g)
  let a : Ordinary p q L := ⟨f,hf⟩
  obtain ⟨j,hj,_⟩ := uniqueRepresentative p q L a
  refine ⟨a,j,hj,fromReal p q L ⊥ ⊥ ?_⟩
  unfold RealRel
  rw [adj_rep p q L hj]
  refine ⟨H,hH,?_⟩
  rintro t y ⟨i,z,hz,_⟩
  rcases hz with h|h <;> exact False.elim h

open private cylinderBottom_deformation deformation_of_extension
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RealizationPushoutComparison

section Paths
variable {U V : Type 1} [TopologicalSpace U] [TopologicalSpace V]

private def clip (x : ℝ) : I := Set.projIcc 0 1 zero_le_one x
@[fun_prop] private lemma clip_cont : Continuous clip := continuous_projIcc (h := zero_le_one)
@[simp] private lemma clip_val (t : I) : clip t = t := Set.projIcc_val zero_le_one t
@[simp] private lemma clip_zero : clip 0 = 0 := clip_val 0
@[simp] private lemma clip_one : clip 1 = 1 := clip_val 1

private def bend (s t : I) : ℝ := (1 + 2 * (s : ℝ)) * t - s

private def traceSquare (l m r : C(I × U,V))
    (hl : ∀ x, l (0,x) = m (0,x)) (hr : ∀ x, m (1,x) = r (0,x)) :
    C(ℝ × U,V) where
  toFun z := if z.1 ≤ 0 then l (clip (-z.1),z.2) else
    if z.1 ≤ 1 then m (clip z.1,z.2) else r (clip (z.1-1),z.2)
  continuous_toFun := by
    have a : Continuous (fun z : ℝ × U => l (clip (-z.1),z.2)) := by fun_prop
    have b : Continuous (fun z : ℝ × U => m (clip z.1,z.2)) := by fun_prop
    have c : Continuous (fun z : ℝ × U => r (clip (z.1-1),z.2)) := by fun_prop
    apply a.if_le (b.if_le c continuous_fst continuous_const ?_) continuous_fst continuous_const
    · intro z hz; simp [hz,hl]
    · intro z hz; simp [hz,hr]

private lemma trace_edges (l m r : C(I × U,V))
    (hl : ∀ x, l (0,x) = m (0,x)) (hr : ∀ x, m (1,x) = r (0,x))
    (s t : I) (x : U) :
    traceSquare l m r hl hr (bend 0 t,x) = m (t,x) ∧
    traceSquare l m r hl hr (bend s 0,x) = l (s,x) ∧
    traceSquare l m r hl hr (bend s 1,x) = r (s,x) := by
  dsimp only [traceSquare,ContinuousMap.coe_mk]
  have a : bend 0 t = t := by simp [bend]
  have b : bend s 0 = -(s : ℝ) := by simp [bend]
  have c : bend s 1 = 1 + (s : ℝ) := by simp [bend]; ring
  rw [a,b,c]
  refine ⟨?_,?_,?_⟩
  · by_cases h : (t : ℝ) ≤ 0
    · have e : t = 0 := Subtype.ext (le_antisymm h t.property.1)
      simp [e,hl]
    · simp [h,t.property.2]
  · simp [s.property.1]
  · have h : ¬ 1 + (s : ℝ) ≤ 0 := by linarith [s.property.1]
    by_cases hs : 1 + (s : ℝ) ≤ 1
    · have e : s = 0 := Subtype.ext (le_antisymm (by linarith : (s : ℝ) ≤ 0) s.property.1)
      simp [e,hr]
    · simp [h,hs]

private def bentTime (s t : I) := clip (max (-bend s t) (bend s t - 1))

private lemma bentTime_fixed (s t : I) (h : s = 0 ∨ t = 0 ∨ t = 1) : bentTime s t = s := by
  unfold bentTime bend
  rcases h with rfl|rfl|rfl
  · apply Subtype.ext
    change max 0 (min 1 _) = (0 : ℝ)
    apply max_eq_left
    apply le_trans (min_le_right _ _)
    simp only [show ((0 : I) : ℝ) = 0 from rfl]
    exact max_le (by linarith [t.property.1]) (by linarith [t.property.2])
  · rw [max_eq_left (by simp; linarith [s.property.1])]
    simp
  · rw [max_eq_right (by simp; linarith [s.property.1])]
    convert clip_val s using 2
    simp; ring

private def blend (u s t : I) := clip ((1-(u : ℝ))*s + (u : ℝ)*t)
@[simp] private lemma blend_zero (s t : I) : blend 0 s t = s := by simp [blend]
@[simp] private lemma blend_one (s t : I) : blend 1 s t = t := by simp [blend]
@[simp] private lemma blend_self (u s : I) : blend u s s = s := by
  unfold blend; rw [show (1-(u : ℝ))*s + (u : ℝ)*s = s by ring,clip_val]

variable {Y Z : TopCat.{1}} (π : F ⟶ TargetSpace) (b : C(Y,TargetSpace)) (l r : C(Y,F))
abbrev PathsOver := {z : Y × C(I,F) // z.2 0 = l z.1 ∧ z.2 1 = r z.1 ∧
  ∀ t, π (z.2 t) = b z.1}

def pathProjection : TopCat.of (PathsOver π b l r) ⟶ Y :=
  TopCat.ofHom ⟨fun z => z.val.1,by fun_prop⟩

theorem pathHLP (hp : HLP π) (hl : ∀ y, π (l y) = b y) (hr : ∀ y, π (r y) = b y) :
    HLP (pathProjection π b l r) := by
  intro X _ a h ha
  let m : C(I × X,F) := ⟨fun z => (a z.2).val.2 z.1,by fun_prop⟩
  have el (x : X) : (l.comp h) (0,x) = m (0,x) :=
    (congrArg l (ha x).symm).trans (a x).property.1.symm
  have er (x : X) : m (1,x) = (r.comp h) (0,x) :=
    (a x).property.2.1.trans (congrArg r (ha x))
  let G : C((I × X) × I,F) :=
    ⟨fun z => traceSquare (l.comp h) m (r.comp h) el er (bend z.1.1 z.2,z.1.2),
      by unfold bend; fun_prop⟩
  have hg (z : (I × X) × I) : π (G z) = b (h (bentTime z.1.1 z.2,z.1.2)) := by
    obtain ⟨⟨s,x⟩,t⟩ := z
    dsimp only [G,traceSquare,ContinuousMap.coe_mk,bentTime]
    generalize bend s t = v
    split
    · rename_i hv
      rw [max_eq_left (by linarith)]
      exact hl _
    · rename_i hv
      split
      · rename_i hv'
        have e : clip (max (-v) (v-1)) = 0 := by
          apply Subtype.ext
          exact max_eq_left ((min_le_right _ _).trans (max_le (by linarith) (by linarith)))
        rw [e]
        exact ((a x).property.2.2 _).trans (congrArg b (ha x))
      · rw [max_eq_right (by linarith)]
        exact hr _
  let d : C((I × X) × I,I) := ⟨fun z => z.1.1 * z.2 * σ z.2,by fun_prop⟩
  let H : C(I × ((I × X) × I),TargetSpace) := ⟨fun z =>
    b (h (blend z.1 (bentTime z.2.1.1 z.2.2) z.2.1.1,z.2.1.2)),
    by unfold blend bentTime bend; fun_prop⟩
  obtain ⟨k,_,hk,hfix⟩ := liftStationary hp d G H (by
    intro z; simp [H,hg]) (by
    rintro ⟨⟨s,x⟩,t⟩ he u
    have e : s = 0 ∨ t = 0 ∨ t = 1 := by
      have e' : (s : ℝ)*t*(1-t) = 0 := congrArg Subtype.val he
      rw [mul_eq_zero,mul_eq_zero,sub_eq_zero] at e'
      rcases e' with (e|e)|e
      · exact .inl (Subtype.ext e)
      · exact .inr (.inl (Subtype.ext e))
      · exact .inr (.inr (Subtype.ext e.symm))
    simp [H,bentTime_fixed s t e])
  let c : C(I × X,C(I,F)) := ContinuousMap.curry ⟨fun z => k (1,z),by fun_prop⟩
  have hc (z : I × X) : c z 0 = l (h z) ∧ c z 1 = r (h z) ∧ ∀ t, π (c z t) = b (h z) := by
    obtain ⟨s,x⟩ := z
    have e := trace_edges _ _ _ el er s 0 x
    refine ⟨(hfix ((s,x),0) (by simp [d]) 1).trans e.2.1,
      (hfix ((s,x),1) (by simp [d]) 1).trans e.2.2,fun t => ?_⟩
    exact (hk (1,(s,x),t)).trans (by simp [H])
  refine ⟨⟨fun z => ⟨(h z,c z),hc z⟩,by fun_prop⟩,?_,fun _ => rfl⟩
  intro x
  apply Subtype.ext
  refine Prod.ext (ha x).symm (ContinuousMap.ext fun t => ?_)
  exact (hfix ((0,x),t) (by simp [d]) 1).trans (trace_edges _ _ _ el er 0 t x).1

theorem relativeHLP (hp : HLP π) {i : Y ⟶ Z} (hi : ClosedCofibration i)
    (a : C(Z,F)) (g : C(I × Y,F)) (h : C(I × Z,TargetSpace))
    (ha : ∀ z, π (a z) = h (0,z)) (hg : ∀ t y, π (g (t,y)) = h (t,i y))
    (e : ∀ y, g (0,y) = a (i y)) :
    ∃ k : C(I × Z,F), (∀ z, π (k z) = h z) ∧ (∀ z, k (0,z) = a z) ∧
      ∀ t y, k (t,i y) = g (t,y) := by
  obtain ⟨R⟩ := retraction_of_hep hi.2
  obtain ⟨d,hd⟩ := zero_set_of_cofibration hi
  obtain ⟨_,G,hG⟩ := hi.2 F a ⟨fun y => g (1,y),by fun_prop⟩
    { toContinuousMap := g, map_zero_left := e, map_one_left := fun _ => rfl }
  let H : C(I × (I × Z),I × Z) := ⟨fun z =>
    let w := R.R (σ z.1 * z.2.1,z.2.2)
    (clip ((z.1 : ℝ)*z.2.1 + w.1),w.2),by fun_prop⟩
  have H₀ (w : I × Z) : H (0,w) = R.R w := by simp [H]
  have H₁ (w : I × Z) : H (1,w) = w := by simp [H,R.start]
  have Hfix (s : I) (w : I × Z) (hw : w.1 = 0 ∨ w.2 ∈ Set.range i) : H (s,w) = w := by
    obtain ⟨t,z⟩ := w
    change t = 0 ∨ z ∈ Set.range i at hw
    rcases hw with rfl|⟨y,rfl⟩
    · simp [H,R.start]
    · simp [H,R.fixed,show (s : ℝ)*t + (1-(s : ℝ))*t = t by ring]
  let δ : C(I × Z,I) := ⟨fun w => w.1 * d w.2,by fun_prop⟩
  obtain ⟨k,_,hk,hc⟩ := liftStationary hp δ (G.toContinuousMap.comp R.R) (h.comp H) (by
    intro w
    change π (G (R.R w)) = h (H (0,w))
    rw [H₀]
    have hw := R.lands w
    generalize R.R w = u at *
    obtain ⟨t,z⟩ := u
    change t = 0 ∨ z ∈ Set.range i at hw
    rcases hw with rfl|⟨y,rfl⟩
    · rw [G.apply_zero]; exact ha z
    · rw [hG]; exact hg t y) (by
    intro w hw s
    have he : (w.1 : ℝ) * d w.2 = 0 := congrArg Subtype.val hw
    have hw' : w.1 = 0 ∨ w.2 ∈ Set.range i :=
      (mul_eq_zero.mp he).imp (fun e => Subtype.ext e) (fun e => (hd _).mp (Subtype.ext e))
    exact congrArg h ((Hfix s w hw').trans (Hfix 0 w hw').symm))
  refine ⟨⟨fun w => k (1,w),by fun_prop⟩,fun w => (hk _).trans (congrArg h (H₁ w)),?_,?_⟩
  · intro z
    refine (hc (0,z) (by simp [δ]) 1).trans ?_
    change G (R.R (0,z)) = _
    rw [R.start,G.apply_zero]
  · intro t y
    refine (hc (t,i y) (by simp [δ,(hd _).mpr (show i y ∈ Set.range i from ⟨y,rfl⟩)]) 1).trans ?_
    change G (R.R (t,i y)) = _
    rw [R.fixed,hG]; rfl
end Paths

section RelativeCylinder
open P202.Topology
open private Space DoubleMappingCylinder.left DoubleMappingCylinder.right middle middle_zero middle_one desc family points
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RealizationPushoutComparison
variable {D W C₀ Z : TopCat.{1}} (i : D ⟶ W) (a : D ⟶ C₀) (s : C(W,Z)) (j : C₀ ⟶ Z)
    (e : ∀ x, s (i x) = j (a x))

local notation "R₀" => Space i.hom a.hom
local notation "west" => DoubleMappingCylinder.left i.hom a.hom
local notation "east" => DoubleMappingCylinder.right i.hom a.hom
local notation "mid₀" => middle i.hom a.hom
open P202.Topology.MappingCylinder (bottom top cylinder cylinder_one retract height descend)

private def sideMap : C(MappingCylinder.Space a.hom,R₀) :=
  descend a.hom ⟨fun z => mid₀ (z.2,z.1),by fun_prop⟩ east (middle_one _ _)

private lemma westEquiv (ha : HasHomotopyInverse a.hom) : HasHomotopyInverse west := by
  obtain ⟨r,H,hr,hH⟩ := cylinderBottom_deformation a.hom ha
  let k := sideMap i a
  have kb (x : D) : k (bottom a.hom x) = west (i x) := middle_zero _ _ x
  let v := desc i.hom a.hom (ContinuousMap.id W) (i.hom.comp (r.comp (top a.hom)))
    (⟨fun z => i (r (cylinder a.hom (z.2,z.1))),by fun_prop⟩)
    (fun x => congrArg i (hr x)) (fun x => congrArg (fun y => i (r y)) (cylinder_one a.hom x))
  let G := family i.hom a.hom
    (⟨fun z => west z.2,by fun_prop⟩)
    (⟨fun z => k (H (z.1,top a.hom z.2)),by fun_prop⟩)
    (⟨fun z => k (H (z.1,cylinder a.hom (z.2.2,z.2.1))),by fun_prop⟩)
    (fun t x => (congrArg k (hH t x)).trans (kb x))
    (fun t x => congrArg (fun y => k (H (t,y))) (cylinder_one a.hom x))
  refine ⟨v,.refl _,ContinuousMap.Homotopic.symm ⟨{
    toContinuousMap := G
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro z; exact congrFun (points i.hom a.hom (p := fun z => G (0,z)) (q := id)
      (fun _ => rfl) (fun y => congrArg k (H.apply_zero (top a.hom y)))
      (fun x => congrArg k (H.apply_zero (cylinder a.hom (x.2,x.1))))) z
  · intro z
    have hk (y) : k (H (1,y)) = west (i (r y)) :=
      (congrArg k (H.apply_one y)).trans (kb _)
    exact congrFun (points i.hom a.hom (p := fun z => G (1,z)) (q := fun z => west (v z))
      (fun _ => rfl) (fun y => hk (top a.hom y))
      (fun x => hk (cylinder a.hom (x.2,x.1)))) z

private def pairMap (e : ∀ x, s (i x) = j (a x)) : C(R₀,MappingCylinder.Space s) :=
  desc i.hom a.hom (bottom s) ((top s).comp j.hom)
    (⟨fun z => cylinder s (i z.2,z.1),by fun_prop⟩)
    (fun _ => rfl) (fun x => (cylinder_one s (i x)).trans (congrArg (top s) (e x)))

include e in
private lemma pairEquiv (ha : HasHomotopyInverse a.hom) (hs : HasHomotopyInverse s) :
    HasHomotopyInverse (pairMap i a s j e) := by
  apply inverse_cancel (westEquiv i a ha)
  have hr : HasHomotopyInverse (retract s) :=
    ⟨top s,(MappingCylinder.retractEquivalence s).left_inv,
      (MappingCylinder.retractEquivalence s).right_inv⟩
  exact inverse_cancel_left hr hs

private lemma prismExtension (hi : ClosedCofibration i)
    (l r : C(I × W,F)) (g : C(W × I,F)) (u : C(I × I × D,F))
    (gl : ∀ x, g (x,0) = l (0,x)) (gr : ∀ x, g (x,1) = r (0,x))
    (ul : ∀ t x, u (t,0,x) = l (t,i x)) (ur : ∀ t x, u (t,1,x) = r (t,i x))
    (ug : ∀ v x, u (0,v,x) = g (i x,v)) :
    ∃ k : C(I × W × I,F), (∀ x v, k (0,x,v) = g (x,v)) ∧
      (∀ t x, k (t,x,0) = l (t,x)) ∧ (∀ t x, k (t,x,1) = r (t,x)) ∧
      ∀ t v x, k (t,i x,v) = u (t,v,x) := by
  let Y := TopCat.of (I × W)
  let T₀ := TopCat.of PUnit.{2}
  let π : F ⟶ T₀ := TopCat.ofHom (.const _ PUnit.unit)
  let b : C(Y,T₀) := .const _ PUnit.unit
  have hp : HLP π := by
    intro X _ a h _
    exact ⟨⟨fun z => a z.2,by fun_prop⟩,fun _ => rfl,fun _ => Subsingleton.elim _ _⟩
  let M := PathsOver π b l r
  let A₀ : C(W,M) := ⟨fun x => ⟨((0,x),g.curry x),gl x,gr x,fun _ => rfl⟩,by fun_prop⟩
  let U : C((I × D) × I,F) := ⟨fun z => u (z.1.1,z.2,z.1.2),by fun_prop⟩
  let A₁ : C(I × D,M) := ⟨fun z => ⟨((z.1,i z.2),U.curry z),ul _ _,ur _ _,fun _ => rfl⟩,
    by fun_prop⟩
  obtain ⟨K,hK,h₀,h₁⟩ := relativeHLP _ (pathHLP π b l r hp (fun _ => rfl) (fun _ => rfl))
    hi A₀ A₁ (ContinuousMap.id Y) (fun _ => rfl) (fun _ _ => rfl)
    (fun x => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun v => ug v x)))
  refine ⟨⟨fun z => (K (z.1,z.2.1)).val.2 z.2.2,by fun_prop⟩,?_,?_,?_,?_⟩
  · exact fun x v => congrArg (fun y : M => y.val.2 v) (h₀ x)
  · exact fun t x => (K (t,x)).property.1.trans (congrArg l (hK (t,x)))
  · exact fun t x => (K (t,x)).property.2.1.trans (congrArg r (hK (t,x)))
  · exact fun t v x => congrArg (fun y : M => y.val.2 v) (h₁ t x)

include e in
private lemma pairZero (hj : ClosedCofibration j)
    (pre : ∀ x, s x ∈ Set.range j → x ∈ Set.range i) :
    ∃ d : C(MappingCylinder.Space s,I), ∀ z, d z = 0 ↔ z ∈ Set.range (pairMap i a s j e) := by
  obtain ⟨c,hc⟩ := zero_set_of_cofibration hj
  let d : C(MappingCylinder.Space s,I) := ⟨fun z => height s z * c (retract s z),by fun_prop⟩
  refine ⟨d,fun z => ⟨?_,?_⟩⟩
  · induction z using Quot.ind with
    | _ w =>
      rcases w with ⟨x,t⟩|y
      · intro h
        have h' : (t : ℝ) * c (s x) = 0 := congrArg Subtype.val h
        rcases mul_eq_zero.mp h' with ht|hx
        · have ht' : t = 0 := Subtype.ext ht
          subst t; exact ⟨west x,rfl⟩
        · obtain ⟨y,rfl⟩ := pre x ((hc _).mp (Subtype.ext hx))
          exact ⟨mid₀ (t,y),rfl⟩
      · change 1 * c y = 0 → _
        rw [one_mul,hc]
        rintro ⟨x,rfl⟩; exact ⟨east x,rfl⟩
  · rintro ⟨x,rfl⟩
    induction x using Quot.ind with
    | _ w =>
      rcases w with y|y|⟨t,y⟩
      · change 0 * c (s y) = 0; rw [zero_mul]
      · change 1 * c (j y) = 0; rw [one_mul]; exact (hc _).mpr ⟨y,rfl⟩
      · change t * c (s (i y)) = 0
        rw [e,(hc _).mpr (show j (a y) ∈ Set.range j from ⟨_,rfl⟩),mul_zero]

include e in
private lemma pairHEP (hi : ClosedCofibration i) (hj : ClosedCofibration j) :
    HasHomotopyExtension (TopCat.ofHom (pairMap i a s j e)) := by
  intro V f g H
  let G : (f.comp (top s) |>.comp j.hom).Homotopy (g.comp east) :=
    { toContinuousMap := ⟨fun z => H (z.1,east z.2),by fun_prop⟩
      map_zero_left := fun y => H.apply_zero (east y)
      map_one_left := fun y => H.apply_one (east y) }
  obtain ⟨_,J,hJ⟩ := hj.2 V _ _ G
  let l : C(I × W,V) := ⟨fun z => H (z.1,west z.2),by fun_prop⟩
  let r : C(I × W,V) := ⟨fun z => J (z.1,s z.2),by fun_prop⟩
  let u : C(I × I × D,V) := ⟨fun z => H (z.1,mid₀ z.2),by fun_prop⟩
  obtain ⟨k,h₀,hl,hr,hu⟩ := prismExtension i hi l r (f.comp (cylinder s)) u
    (fun x => (H.apply_zero (west x)).symm)
    (fun x => (congrArg f (cylinder_one s x)).trans (J.apply_zero (s x)).symm)
    (fun t x => congrArg (fun y => H (t,y)) (middle_zero _ _ x))
    (by
      intro t x
      change H (t,mid₀ (1,x)) = J (t,s (i x))
      rw [middle_one,e,hJ]; rfl)
    (fun v x => H.apply_zero (mid₀ (v,x)))
  let m : C((W × I) × I,V) := ⟨fun z => k (z.2,z.1),by fun_prop⟩
  let n : C(Z × I,V) := ⟨fun z => J (z.2,z.1),by fun_prop⟩
  let K := descend s m.curry n.curry (fun x => ContinuousMap.ext fun t => hr t x)
  refine ⟨⟨fun y => K y 1,by fun_prop⟩,{
    toContinuousMap := ⟨fun z => K z.2 z.1,by fun_prop⟩
    map_zero_left := ?_
    map_one_left := fun _ => rfl },?_⟩
  · intro y
    induction y using Quot.ind with
    | _ w =>
      rcases w with ⟨x,v⟩|z
      · exact h₀ x v
      · exact J.apply_zero z
  · intro t y
    exact congrFun (points i.hom a.hom (p := fun z => K (pairMap i a s j e z) t)
      (q := fun z => H (t,z)) (hl t) (hJ t) (fun z => hu t z.1 z.2)) y

include e in
theorem descendRelative (hi : ClosedCofibration i) (hj : ClosedCofibration j)
    (ha : HasHomotopyInverse a.hom) (hs : HasHomotopyInverse s)
    (pre : ∀ x, s x ∈ Set.range j → x ∈ Set.range i)
    {π : F ⟶ TargetSpace} (hp : HLP π) (b : C(Z,TargetSpace)) (g : C(W,F)) (u : C(C₀,F))
    (hg : ∀ x, π (g x) = b (s x)) (hu : ∀ x, π (u x) = b (j x))
    (he : ∀ x, g (i x) = u (a x)) :
    ∃ f : C(Z,F), (∀ y, π (f y) = b y) ∧ (∀ y, f (j y) = u y) ∧
      ∃ H : g.Homotopy (f.comp s), (∀ z, π (H z) = b (s z.2)) ∧
        ∀ t x, H (t,i x) = g (i x) := by
  let m := pairMap i a s j e
  obtain ⟨r,H,hr,hH⟩ := deformation_of_extension (TopCat.ofHom m)
    (pairHEP i a s j e hi hj) (pairEquiv i a s j e ha hs)
  obtain ⟨d,hd⟩ := pairZero i a s j e hj pre
  let G := desc i.hom a.hom g u (⟨fun z => g (i z.2),by fun_prop⟩) (fun _ => rfl) he
  have hG : ∀ z, π (G z) = b (retract s (m z)) :=
    congrFun (points i.hom a.hom (p := fun z => π (G z)) (q := fun z => b (retract s (m z)))
      hg hu (fun z => hg (i z.2)))
  obtain ⟨k,hk,ke⟩ := liftDeformation hp m r H hr hH d hd G (b.comp (retract s)) hG
  refine ⟨k.comp (top s),fun y => hk (top s y),fun y => ke (east y),{
    toContinuousMap := ⟨fun z => k (cylinder s (z.2,z.1)),by fun_prop⟩
    map_zero_left := fun x => ke (west x)
    map_one_left := fun x => congrArg k (cylinder_one s x) },
    fun z => hk (cylinder s (z.2,z.1)),fun t x => ke (mid₀ (t,x))⟩
end RelativeCylinder

section Applications
variable [B.Finite] [L.Finite]

theorem descendSample {r : Rank} (hp : Spherical r p)
    {π : F ⟶ TargetSpace} (hπ : HLP π) (b : C(E × |L|,TargetSpace))
    (g : C(|P|,F)) (u : C({z // fixed p L A K z},F))
    (hg : ∀ x, π (g x) = b (sample p L x)) (hu : ∀ x, π (u x) = b x.val)
    (he : ∀ x (hx : fixed p L A K (sample p L x)), g x = u ⟨sample p L x,hx⟩) :
    ∃ f : C(E × |L|,F), (∀ y, π (f y) = b y) ∧
      (∀ y : {z // fixed p L A K z}, f y.val = u y) ∧
      ∃ H : g.Homotopy (f.comp (sample p L)), (∀ z, π (H z) = b (sample p L z.2)) ∧
        ∀ t x, OnFace p L A K x → H (t,x) = g x := by
  obtain ⟨D,C₀,i,j,a,hi,hj,ha,w,rj,ri⟩ := comparison_faces p L A K hp
  have e (x : D) : sample p L (i x) = j (a x) := ConcreteCategory.congr_hom w x
  have pre (x) : sample p L x ∈ Set.range j → x ∈ Set.range i := by
    rw [rj,ri,onFace_iff]; exact id
  let v : C(C₀,{z // fixed p L A K z}) :=
    ⟨fun x => ⟨j x,(rj _).mp ⟨_,rfl⟩⟩,by fun_prop⟩
  obtain ⟨f,hf,hv,H,hH,hfix⟩ := descendRelative i a (sample p L) j e hi hj ha
    (sample_equivalence p L hp) pre hπ b g (u.comp v) hg (fun y => hu (v y)) (by
      intro x
      have hx := (onFace_iff p L A K _).mp ((ri _).mp (show i x ∈ Set.range i from ⟨_,rfl⟩))
      exact (he _ hx).trans (congrArg u (Subtype.ext (e x))))
  refine ⟨f,hf,?_,H,hH,?_⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := (rj _).mpr hy
    exact hv x
  · intro t x hx
    obtain ⟨y,rfl⟩ := (ri _).mpr hx
    exact hfix t y

theorem reflectRelative {r : Rank} (hp : Spherical r p) (hq : HLP q)
    {f h : Ordinary p q L} {g j : SimplicialMap p q L}
    (hg : Represents p q L f g) (hj : Represents p q L h j)
    (w : simRel p q L A K g j) : topRel p q L A K f h := by
  let Y := TopCat.of (E × |L|)
  let b : C(Y,|B|) := ⟨fun z : E × |L| => p z.1,by fun_prop⟩
  let M := PathsOver q b f.val h.val
  have hw := toReal p q L A K w
  unfold RealRel at hw
  rw [adj_rep p q L hg,adj_rep p q L hj] at hw
  obtain ⟨H,hH,hfix⟩ := hw
  let k : C(|P| × I,F) := ⟨fun z => H (z.2,z.1),by fun_prop⟩
  let v : C(|P|,M) := ⟨fun x => ⟨(sample p L x,k.curry x),
    H.apply_zero x,H.apply_one x,fun t => hH (t,x)⟩,by fun_prop⟩
  let c : C({z // fixed p L A K z} × I,F) := ⟨fun z => f.val z.1.val,by fun_prop⟩
  let u : C({z // fixed p L A K z},M) := ⟨fun z => ⟨(z.val,c.curry z),rfl,
    fixed_eq_of_simRel p q L A K hp.1 hg hj w _ z.property,fun _ => f.property _⟩,by fun_prop⟩
  obtain ⟨a,ha,hu,_⟩ := descendSample p L A K hp
    (pathHLP q b f.val h.val hq f.property h.property) (ContinuousMap.id Y) v u
    (fun _ => rfl) (fun _ => rfl) (by
      intro x hx
      exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t =>
        hfix t x ((onFace_iff p L A K x).mpr hx))))
  refine ⟨{
    toContinuousMap := ⟨fun z => (a z.2).val.2 z.1,by fun_prop⟩
    map_zero_left := fun z => (a z).property.1.trans (congrArg f.val (ha z))
    map_one_left := fun z => (a z).property.2.1.trans (congrArg h.val (ha z)) },
    fun z => ((a z.2).property.2.2 z.1).trans (congrArg b (ha z.2)),?_⟩
  exact fun t z hz => congrArg (fun x : M => x.val.2 t) (hu ⟨z,hz⟩)
end Applications

theorem comparison : Comparison := by
  intro r s B L _ _ E F p q hp hq
  refine ⟨uniqueRepresentative p q L,fun A K => ⟨fun f h g j hg hj =>
    ⟨fromOrdinary p q L A K hg hj,reflectRelative p q L A K hp hq.1 hg hj⟩,?_⟩⟩
  intro u g hu he
  let b : C(E × |L|,|B|) := ⟨fun z => p z.1,by fun_prop⟩
  obtain ⟨f,hf,hu',H,hH,hfix⟩ := descendSample p L A K hp hq.1 b
    (adj q g.val).hom u (over_adj p q L g) hu (by
      unfold adj; rw [Adjunction.homEquiv_counit]; exact he)
  let a : Ordinary p q L := ⟨f,hf⟩
  obtain ⟨j,hj,_⟩ := uniqueRepresentative p q L a
  refine ⟨a,j,hj,hu',fromReal p q L A K ?_⟩
  unfold RealRel
  rw [adj_rep p q L hj]
  exact ⟨H,hH,hfix⟩

end IndexGeometry.TOP08.SphereComparison
