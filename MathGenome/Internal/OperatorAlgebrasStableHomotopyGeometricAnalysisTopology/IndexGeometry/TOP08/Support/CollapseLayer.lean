import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrassCW
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSphereConn
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseLayer
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreFilteredPairing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreEvaluation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ExactCouple

noncomputable section
namespace IndexGeometry.TOP08.CollapseComparison
open TOP05.Couples
universe u
section Layer
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
variable {W X : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
    (D : Sectioned W) (E : Sectioned X) (d₁ d₂ : C(W,X)) (n p : ℤ)

omit [Finite (Σ j, Cell X j)] in
lemma rectangleCover (h : productSkeleton d₁ d₂ n) :
    rectangle D d₁ d₂ n p ∪ old D d₁ d₂ n p = Set.univ := by
  have mono {a b : ℤ} (hab : a ≤ b) : skeleton X a ⊆ skeleton X b := by
    intro x hx
    obtain ⟨m,hm,hc⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨m,hm.trans hab,hc⟩
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨i,j,hij,hi,hj⟩ := h (D.proj z)
  by_cases e : i ≤ n-p-1
  · exact .inr (.inl (mono e hi))
  by_cases f : j ≤ p-1
  · exact .inr (.inr (mono f hj))
  exact .inl ⟨mono (by omega) hi,mono (by omega) hj⟩

/-- Only the transported section over the rectangle is used. The input
family may already include a parameter smash. -/
theorem onLayer (h : productSkeleton d₁ d₂ n)
    (v : C(rectangle D d₁ d₂ n p,upper E n p))
    (overBase : ∀ z, E.proj (v z).val = d₁ (D.proj z.val))
    (zero : ∀ z, d₂ (D.proj z.val) ∈ skeleton X (p-1) ∨ (∃ w, z.val = D.sec w) →
      (v z).val = E.sec (d₁ (D.proj z.val))) :
    ∃ g : BasedMap D.reduced (layerSpace E n p),
      (∀ z, g (D.collapse z.val) = insertLayer E n p (v z)) ∧
      ∀ z ∈ old D d₁ d₂ n p, g (D.collapse z) = (layerSpace E n p).point := by
  classical
  let A := rectangle D d₁ d₂ n p
  let B := old D d₁ d₂ n p
  let Y := layerSpace E n p
  let f : D.total → Y := fun z => if hz : z ∈ A then insertLayer E n p (v ⟨z,hz⟩) else Y.point
  have fa (z : A) : f z = insertLayer E n p (v z) := dite_eq_left z.property
  have kill (z : D.total) (hz : z ∈ B ∨ ∃ w, z = D.sec w) : f z = Y.point := by
    by_cases ha : z ∈ A
    · rw [show f z = _ from fa ⟨z,ha⟩]
      apply Quot.sound
      apply LayerRel.zero
      rcases hz with (h₁|h₂)|h₃
      · exact .inl (by rw [overBase]; exact h₁)
      · exact .inr ⟨_,zero _ (.inl h₂)⟩
      · exact .inr ⟨_,zero _ (.inr h₃)⟩
    · exact dite_eq_right ha
  have cf : Continuous f := by
    have ca : ContinuousOn f A := continuousOn_iff_continuous_domRestrict.mpr
      (show Continuous (A.domRestrict f) from
        ((insertLayer E n p).continuous.comp v.continuous).congr (fun z => (fa z).symm))
    have cb : ContinuousOn f B := continuousOn_const.congr (fun z hz => kill z (.inl hz))
    have c₁ := fun j => (FibreFilteredPairing.closedSkeleton X j).preimage
      (d₁.continuous.comp D.proj.continuous)
    have c₂ := fun j => (FibreFilteredPairing.closedSkeleton X j).preimage
      (d₂.continuous.comp D.proj.continuous)
    apply continuousOn_univ.mp
    rw [← rectangleCover D d₁ d₂ n p h]
    exact ca.union_of_isClosed cb ((c₁ _).inter (c₂ _)) ((c₁ _).union (c₂ _))
  let F : D.total ⊕ (PUnit : Type u) → Y := Sum.elim f (fun _ => Y.point)
  have rel : ∀ a b, D.SectionRel a b → F a = F b := by
    intro _ _ r
    cases r with
    | sectionPt w => exact kill _ (.inr ⟨w,rfl⟩)
  exact ⟨⟨⟨Quot.lift F rel,continuous_quot_lift _ (continuous_sumElim.mpr
    ⟨cf,continuous_const⟩)⟩,rfl⟩,fa,fun z hz => kill z (.inl hz)⟩

/-- Transport input along the second component, evaluate the partial
section there, and transport the result to the first component.
The zero condition is imposed only on the old section skeleton. -/
theorem transportedLayer (h : productSkeleton d₁ d₂ n)
    (P : Sectioned X)
    (u : C(D.total,P.total))
    (hu : ∀ z, P.proj (u z) = d₂ (D.proj z))
    (bu : ∀ w, u (D.sec w) = P.sec (d₂ w))
    (s : FibreEvaluationSpec.MapRel
      (FibreEvaluationSpec.restrict P (skeleton X p))
      (FibreEvaluationSpec.restrict E (skeleton X p))
      {x | x.val ∈ skeleton X (p-1)})
    (v : C({z : W × E.total // E.proj z.2 = d₂ z.1},E.total))
    (hv : ∀ z, E.proj (v z) = d₁ z.val.1)
    (bv : ∀ z, z.val.2 = E.sec (d₂ z.val.1) → v z = E.sec (d₁ z.val.1)) :
    ∃ g : BasedMap D.reduced (layerSpace E n p),
      (∀ z ∈ old D d₁ d₂ n p, g (D.collapse z) = (layerSpace E n p).point) ∧
      ∀ z : rectangle D d₁ d₂ n p, ∃ y : upper E n p, ∃ e,
        y.val = v ⟨(D.proj z.val,(s.map ⟨u z.val,by rw [hu]; exact z.property.2⟩).val),e⟩ ∧
        g (D.collapse z.val) = insertLayer E n p y := by
  let A := rectangle D d₁ d₂ n p
  let a : C(A,(FibreEvaluationSpec.restrict P (skeleton X p)).total) :=
    ⟨fun z => ⟨u z.val,by rw [hu]; exact z.property.2⟩,
      (u.continuous.comp continuous_subtype_val).subtype_mk (fun z => (hu z.val).symm ▸ z.property.2)⟩
  have eq (z : A) : E.proj (s.map (a z)).val = d₂ (D.proj z.val) :=
    (congrArg Subtype.val (s.over (a z))).trans (hu z.val)
  let b : C(A,{z : W × E.total // E.proj z.2 = d₂ z.1}) :=
    ⟨fun z => ⟨(D.proj z.val,(s.map (a z)).val),eq z⟩,
      ((D.proj.continuous.comp continuous_subtype_val).prodMk
        (continuous_subtype_val.comp (s.map.continuous.comp a.continuous))).subtype_mk eq⟩
  let f : C(A,upper E n p) :=
    ⟨fun z => ⟨v (b z),by rw [hv]; exact z.property.1⟩,
      (v.continuous.comp b.continuous).subtype_mk (fun z => (hv (b z)).symm ▸ z.property.1)⟩
  have zero (z : A) (hz : d₂ (D.proj z.val) ∈ skeleton X (p-1) ∨ ∃ w, z.val = D.sec w) :
      (f z).val = E.sec (d₁ (D.proj z.val)) := by
    apply bv (b z)
    change (s.map (a z)).val = E.sec (d₂ (D.proj z.val))
    rcases hz with hz|⟨w,hw⟩
    · have hh : P.proj (a z).val ∈ skeleton X (p-1) := (hu z.val).symm ▸ hz
      exact (congrArg Subtype.val (s.vanishes (a z) hh)).trans (congrArg E.sec (hu z.val))
    · let x := (FibreEvaluationSpec.restrict P (skeleton X p)).proj (a z)
      have ex : a z = (FibreEvaluationSpec.restrict P (skeleton X p)).sec x := by
        apply Subtype.ext
        change u z.val = P.sec (P.proj (u z.val))
        rw [hu,hw,bu,D.law]
      rw [ex,s.based]
      exact congrArg E.sec (hu z.val)
  obtain ⟨g,r,t⟩ := onLayer D E d₁ d₂ n p h f (fun z => hv (b z)) zero
  exact ⟨g,t,fun z => ⟨f z,eq z,rfl,r z⟩⟩

open CellPages.SectionIncidence FibreEvaluationSpec

/-- Fibration transport supplies both maps used in the layer construction,
including at positive suspension heights. -/
theorem mobileLayer [LocallyCompactSpace W] (h : productSkeleton d₁ d₂ n)
    (P : Sectioned X) (mP : Mobile P) (mE : Mobile E)
    (ι : C(W,X)) (j : Journey ι d₂) (k : Journey d₂ d₁)
    (s : MapRel (restrict P (skeleton X p)) (restrict E (skeleton X p))
      {x | x.val ∈ skeleton X (p-1)}) :
    ∃ (a : Motion j P) (b : Motion k E)
      (g : BasedMap (rebase ι P).reduced (layerSpace E n p)),
      (∀ z ∈ old (rebase ι P) d₁ d₂ n p, g ((rebase ι P).collapse z) =
        (layerSpace E n p).point) ∧
      ∀ z : rectangle (rebase ι P) d₁ d₂ n p, ∃ y : upper E n p, ∃ e,
        y.val = b.move ⟨(z.val.val.1,(s.map ⟨a.move z.val,by
          erw [a.proj z.val]; exact z.property.2⟩).val),e⟩ ∧
        g ((rebase ι P).collapse z.val) = insertLayer E n p y := by
  obtain ⟨a⟩ := mP j
  obtain ⟨b⟩ := mE k
  let Z := {z : W × E.total // E.proj z.2 = d₂ z.1}
  let swap : C(Z,Graph d₂ E.proj) :=
    ⟨fun z => ⟨z.val,z.property.symm⟩,continuous_subtype_val.subtype_mk (fun z => z.property.symm)⟩
  let v := b.move.comp swap
  have bv (z : Z) (hz : z.val.2 = E.sec (d₂ z.val.1)) : v z = E.sec (d₁ z.val.1) :=
    (congrArg b.move (show swap z = ⟨(z.val.1,E.sec (d₂ z.val.1)),(E.law _).symm⟩ from
      Subtype.ext (Prod.ext rfl hz))).trans (b.sec z.val.1)
  obtain ⟨g,t,r⟩ := transportedLayer (rebase ι P) E d₁ d₂ n p h P
    a.move a.proj a.sec s v (fun z => b.proj (swap z)) bv
  refine ⟨a,b,g,t,?_⟩
  intro z
  obtain ⟨y,e,hv,hg⟩ := r z
  exact ⟨y,e.symm,hv,hg⟩
end Layer

section Evaluation
open ThomFamily FibreEvaluationSpec SectionModel FibreEvaluation
open Towers (ops)
open FilteredPairing (R)
open CollapseDualitySpec
open FibreStableCone (comp post post_comp post_ident)
open P202.Cellular
attribute [local instance] Pinch.stableGroup
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X U V : TopCat.{u}} (D E : Sectioned X) (d : ℕ)

/-- Stable composition on the right by the collapse, after reducing
a fibre map by the two sections. -/
def evaluate (a : classes D d) : Stable D E ∅ →+ classes E d :=
  ((Composition.compose (sphere d) (R D) (R E)).flip a).comp
    (naturalEvaluation.ev D E)

theorem evaluate_formula (a : classes D d) :
    evaluates D E d a (evaluate D E d a) := by
  obtain ⟨r,s,formula⟩ := naturalEvaluation.formula D E
  refine ⟨r,s,?_⟩
  intro m h v e
  obtain ⟨g,hg,eq⟩ := formula m h
  refine ⟨g,eq,?_⟩
  change Composition.act (sphere d) (naturalEvaluation.ev D E _) a = _
  rw [hg,e]
  exact Composition.act_cls m g v

def postEquiv {A B : Sectioned pt.{u}} (K : Sectioned pt.{u})
    (f : Maps A B) (g : Maps B A)
    (l : ∀ z, g.map (f.map z) = z) (r : ∀ z, f.map (g.map z) = z) :
    Stable K A ∅ ≃+ Stable K B ∅ where
  toFun := post ops K f
  invFun := post ops K g
  left_inv x := by
    rw [post_comp,show comp g f = ident A from FibreStableCone.extMap l,post_ident]
  right_inv x := by
    rw [post_comp,show comp f g = ident B from FibreStableCone.extMap r,post_ident]
  map_add' := map_add _

open ThomFamilies.FibreModel
variable (p : C(U,X)) (q : C(V,X)) (k l n : ℕ)

def commonRank : thomPi q l n ≃+ classes (stage (fibreCone q) k) (n+k+l) := by
  let W := atPt (TOP05.Spaces.plus pt.{u})
  let B := fibreCone q
  let a := ((n : ℤ)+l).toNat
  let b := (-((n : ℤ)+l)).toNat
  let root := Composition.adjust W (atPt (space q)) a b (n+l) 0 (by unfold a b; omega)
  let c := postEquiv (sphere (n+l)) (ptMap (coneIn q)) (ptMap (coneOut q))
    (coneEquiv q).apply_symm_apply (coneEquiv q).symm_apply_apply
  let s := Composition.adjust W (R B) (n+l) 0 (n+k+l) k (by omega)
  let t := postEquiv (sphere (n+k+l)) (ThomMap.enter B k) (ThomMap.leave B k)
    ((ReductionMaps.reduction B).e k).apply_symm_apply
    ((ReductionMaps.reduction B).e k).symm_apply_apply
  exact ((root.trans c).trans s).trans t

variable [CWStructure X] [Finite (Σ j, Cell X j)]

theorem thomTarget :
    Nonempty ((thom q l).target.A (0-n) ≃+ classes (stage (fibreCone q) k) (n+k+l)) := by
  obtain ⟨_,_,t,_⟩ := (thom q l).presents
  have h : Nonempty ((thom q l).target.A (0-n) ≃+ thomPi q l (-(0-n))) := ⟨t _⟩
  rw [zero_sub,neg_neg] at h
  rw [zero_sub]
  exact ⟨h.some.trans (commonRank q k l n)⟩

theorem sectionTarget (hq : Fibration q) :
    Nonempty ((sections p q k l CellPages.unitParam).T.A 0 ≃+
      Stable (stage (fibreCone p) l) (stage (fibreCone q) k) ∅) := by
  exact ThomMap.unparametrized p q k l hq 0 0
/-- Descend through the cells strictly above the desired skeleton. -/
theorem liftThroughZeroLayers {C : Couple.{u}} (A : Target C) (p i : ℤ)
    (vanish : ∀ r < p, Subsingleton (C.E r i)) :
    Function.Surjective (A.f p i) := by
  obtain ⟨l,hl⟩ := A.exhaustive i
  have aux (m : ℕ) : min l p + m ≤ p → Function.Surjective (A.f (min l p + m) i) := by
    induction m with
    | zero => exact fun _ => (hl _ (by omega)).2
    | succ m ih =>
      intro h y
      obtain ⟨z,rfl⟩ := ih (by omega) y
      let := vanish (min l p + m) (by omega)
      obtain ⟨w,hw⟩ := (ij z).mp (Subsingleton.elim _ _)
      rw [Nat.cast_succ,← add_assoc]
      exact ⟨w,(A.compat _ _ _).symm.trans (congrArg _ hw)⟩
  have h := aux (p - min l p).toNat (by omega)
  rwa [show min l p + ((p - min l p).toNat : ℤ) = p by omega] at h

theorem skeletonLift (x : X) (hp : Spherical p k) (op : Orientation p k)
    (conn : ∀ b : ℤ, b < 0 → Subsingleton (CellPages.thomAt ops p k b x)) :
    Function.Surjective ((thom p k).target.f (-↑n) (-↑n)) := by
  obtain ⟨ω,rows⟩ := secondPages p p k k hp hp op op
  apply liftThroughZeroLayers
  intro r hr
  let m := (-r).toNat
  let b := (n : ℤ)-m
  obtain ⟨_,N,_,_,_,⟨L⟩,_⟩ := rows b
  have := conn b (by unfold b m; omega)
  have : Subsingleton N.constant :=
    ((N.atSite x).trans (N.frame x)).surjective.subsingleton
  have zero : Subsingleton (CellPages.chIndex (thom p k).couple b m) := by
    apply (L.coords m).injective.subsingleton
  unfold CellPages.chIndex at zero
  rwa [show -(m : ℤ)-b = -↑n by unfold b; omega,
    show -(m : ℤ) = r by unfold m; omega] at zero
end Evaluation
end IndexGeometry.TOP08.CollapseComparison

noncomputable section
namespace IndexGeometry.TOP08.CollapseComparison
open JointTopology.Homotopy JointGeometry.Spectra.Specs ThomFamily FibreEvaluationSpec
open CellPages SectionModel
open CellPages.DiskModel (base)
open CollapseDualitySpec (sphere)
open scoped unitInterval RealInnerProductSpace
universe u
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

abbrev Round := C1_1.Spec.Sphere

lemma rotation {k : ℕ} (x y : Round k) :
    ∃ e : Round k ≃ₜ Round k, e x = y := by
  let r := Submodule.reflection (ℝ ∙ (x.val - y.val))ᗮ
  have h : r x.val = y.val := Submodule.reflection_sub (by
    simpa only [Metric.mem_sphere,dist_zero_right] using
      (Metric.mem_sphere.mp x.property).trans (Metric.mem_sphere.mp y.property).symm)
  let f (z : Round k) : Round k := ⟨r z.val,by
    simpa only [Metric.mem_sphere,dist_zero_right,r.norm_map] using z.property⟩
  have inv : Function.Involutive f := fun z => Subtype.ext (Submodule.reflection_reflection _ _)
  have cf : Continuous f := (r.continuous.comp continuous_subtype_val).subtype_mk _
  exact ⟨⟨⟨f,f,inv,inv⟩,cf,cf⟩,Subtype.ext h⟩

lemma sphereHomeo (m : ℕ) : Nonempty ((sphere.{u} (m+1)).total ≃ₜ Round (m+1)) := by
  let D := atPt (TOP05.Spaces.plus pt.{u})
  let M := DiskModel.sphere D (m+1)
  let x : D.total := Sum.inl PUnit.unit
  obtain ⟨q,p,hq,hb,hf⟩ := Degree.quotientDisk.{u} m
  let Q := ULift.{u} (Round (m+1))
  let j : C(disk.{u} (m+1),Q) := ⟨fun z => ULift.up (q z),continuous_uliftUp.comp q.continuous⟩
  let f : C(disk.{u} (m+1) × D.total,Q) :=
    ⟨fun z => Sum.elim (fun _ => j z.1) (fun _ => ULift.up p) z.2,by
      have : DiscreteTopology D.total := inferInstanceAs (DiscreteTopology (PUnit.{u+1} ⊕ PUnit.{u+1}))
      exact continuous_prod_of_discrete_right.mpr (by
        rintro (a|a)
        · exact j.continuous
        · exact continuous_const)⟩
  obtain ⟨g,hg,eg⟩ := M.extend (ULift.up p) f (by
    intro z hz
    rintro (a|a)
    · exact congrArg ULift.up ((hb z).mpr ((DiskModel.rim_iff _ _).mp hz))
    · rfl) (fun _ => rfl)
  let w : C(disk.{u} (m+1),(sphere.{u} (m+1)).total) :=
    ⟨fun z => M.pair (z,x),M.pair.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have edge (z) (h : q z = p) : w z = base (sphere (m+1)) :=
    M.left z ((DiskModel.rim_iff _ _).mpr ((hb _).mp h)) x
  have fac : Function.FactorsThrough w q := by
    intro z t e
    rcases hf _ _ e with rfl|hz
    · rfl
    exact (edge z hz).trans (edge t (e.symm.trans hz)).symm
  let v := hq.lift w fac
  have ev (z) : v (q z) = w z := DFunLike.congr_fun (hq.lift_comp w fac) z
  have onto : Function.Surjective w := by
    have bp : ∃ z, w z = base (sphere (m+1)) := by
      obtain ⟨z,hz⟩ := hq.surjective p
      exact ⟨z,edge z hz⟩
    intro z
    rcases M.cover z with h|⟨s,(a|a),h⟩
    · rw [h]; exact bp
    · exact ⟨s,h.symm⟩
    · obtain ⟨z,hz⟩ := bp; exact ⟨z,hz.trans ((M.right s).symm.trans h.symm)⟩
  refine ⟨⟨⟨fun z => (g z).down,v,?_,?_⟩,continuous_uliftDown.comp g.continuous,v.continuous⟩⟩
  · intro z
    obtain ⟨t,rfl⟩ := onto z
    exact (congrArg (fun a : Q => v a.down) (eg t x)).trans (ev t)
  · intro z
    obtain ⟨t,rfl⟩ := hq.surjective z
    rw [ev]
    exact congrArg ULift.down (eg t x)

lemma modelHomeo (k : ℕ) :
    ∃ e : Degree.model.{u} k ≃ₜ (sphere.{u} k).total,
      e (Degree.model k).point = base (sphere k) := by
  cases k with
  | zero =>
    let A := FibreFrame.ballBoundary.{u} 0
    have : IsEmpty A := by
      refine ⟨fun z => ?_⟩
      have h : ‖z.down.val‖ = 1 := by
        simpa only [Metric.mem_sphere,dist_zero_right] using z.down.property
      rw [Subsingleton.elim z.down.val 0,norm_zero] at h
      exact zero_ne_one h
    let f := plusMap (FibreFrame.projection.{u} 0)
    let g := TOP05.Cofiber.glue f (BasedMap.id _) (.const _ (TOP05.Spaces.plus pt.{u}).point)
      (by rintro (z|z); exact isEmptyElim (show A from z); rfl) (fun _ => rfl) (fun _ => rfl)
    refine ⟨⟨⟨g,coneInclusion f,?_,fun _ => rfl⟩,g.hom.continuous,
      (coneInclusion f).hom.continuous⟩,rfl⟩
    intro z; refine TOP05.Cofiber.coneInd f (P := fun y => coneInclusion f (g y) = y) ?_ ?_ z
    · exact fun _ => rfl
    · rintro t (z|⟨⟩)
      · exact isEmptyElim (show A from z)
      · exact (coneCylinder_point f t).symm
  | succ k =>
    obtain ⟨f⟩ := Degree.homeo.{u} k
    obtain ⟨g⟩ := sphereHomeo.{u} k
    obtain ⟨r,hr⟩ := rotation (f (Degree.model _).point) (g (base (sphere _)))
    exact ⟨(f.trans r).trans g.symm,g.symm_apply_eq.mpr hr⟩

open P202Specs.Topology in
lemma lowerTrack (a b : ℕ) (h : a+1 < b)
    (f g : Maps (sphere.{u} (a+1)) (sphere b)) : Track f g := by
  obtain ⟨p,q,hq,hb,hf,F⟩ := C1_1.spheres.{0} a
  obtain ⟨e⟩ := sphereHomeo.{u} a
  obtain ⟨r,hr⟩ := rotation (e (base (sphere _))) p
  let d := e.trans r
  have hd : d (base (sphere _)) = p := hr
  obtain ⟨b',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  obtain ⟨w⟩ := sphereHomeo.{u} b'
  let x := w (base (sphere _))
  let m (v : Maps (sphere.{u} (a+1)) (sphere (b'+1))) :
      PointedMap _ _ p x :=
    ⟨⟨fun z => w (v.map (d.symm z)),w.continuous.comp (v.map.continuous.comp d.symm.continuous)⟩,by
      change w (v.map (d.symm p)) = _
      rw [← hd,d.symm_apply_apply]
      exact congrArg w (v.based .unit)⟩
  obtain ⟨G,_,_,eq⟩ := F _ x
  obtain ⟨_,_,_,_,conn⟩ := HSphereConn.sphere (b'+1) (by omega)
  have := conn a h x
  obtain ⟨H⟩ := (eq (m f) (m g)).mp (Subsingleton.elim _ _)
  refine ⟨⟨fun z => w.symm (H (z.1,d z.2)),by fun_prop⟩,?_,?_,fun _ _ => rfl,?_,fun _ _ h => h.elim⟩
  · intro z
    exact (congrArg w.symm (H.map_zero_left (d z))).trans (by
      change w.symm (w (f.map (d.symm (d z)))) = _; simp)
  · intro z
    exact (congrArg w.symm (H.map_one_left (d z))).trans (by
      change w.symm (w (g.map (d.symm (d z)))) = _; simp)
  · intro t y
    change w.symm (H (t,d (base (sphere _)))) = _
    rw [hd,H.eq_fst t (Set.mem_singleton _),(m f).point]
    exact w.symm_apply_apply _

open FibreEvaluation FilteredPairing.Transport
open Towers (ops)

lemma sphereStableZero (a b : ℕ) (h : a < b) :
    Subsingleton (Stable (sphere.{u} a) (sphere b) ∅) := by
  constructor
  intro x y
  obtain ⟨m,f,g,rfl,rfl⟩ := Towers.pair_late x y
  apply Quot.sound
  apply Move.track
  suffices ∀ v w : Maps (stage (sphere.{u} a) (m+2)) (stage (sphere b) (m+2)), Track v w from
    this f g
  unfold sphere
  rw [flatten,flatten]
  exact lowerTrack (a+m+1) (b+(m+2)) (by omega)

lemma homeoEquiv {D E : DiskModel.Pointed.{u}} (e : D.total ≃ₜ E.total)
    (h : e (base D) = base E) : ConeEquiv D E := by
  let f : Maps D E := ⟨⟨e,e.continuous⟩,fun _ => rfl,fun _ => h,fun _ h => h.elim⟩
  let g : Maps E D := ⟨⟨e.symm,e.symm.continuous⟩,fun _ => rfl,
    fun _ => e.symm_apply_eq.mpr h.symm,fun _ h => h.elim⟩
  have aux {B : DiskModel.Pointed.{u}} (v : Maps B B) (hv : ∀ z, v.map z = z) :
      Track v (ident B) :=
    ⟨⟨Prod.snd,continuous_snd⟩,fun z => (hv z).symm,fun _ => rfl,
      fun _ _ => rfl,fun _ _ => rfl,fun _ _ h => h.elim⟩
  exact ⟨f,g,aux _ e.symm_apply_apply,aux _ e.apply_symm_apply⟩

variable {X U : TopCat.{u}} (p : C(U,X)) (k : ℕ)

lemma fibreModel (hp : Spherical p k) (x : X) :
    ConeEquiv (F p x) (atPt (Degree.model.{u} k)) := by
  let A := FibreFrame.ballBoundary.{u} k
  let e := (hp.2 x).some.trans
    (Homeomorph.ulift.symm.toHomotopyEquiv (X := ↥(P202.Cellular.Sphere k)))
  exact ⟨_,_,FibreFrame.modelInverse (A := fibre p x) (B := A) e.toFun e.invFun e.left_inv,
    FibreFrame.modelInverse (A := A) (B := fibre p x) e.invFun e.toFun e.right_inv⟩

theorem fibreConnective (hp : Spherical p k) (x : X) (b : ℤ) (hb : b < 0) :
    Subsingleton (thomAt ops p k b x) := by
  let a := (b+k).toNat
  let c := (-(b+k)).toNat
  obtain ⟨e,he⟩ := modelHomeo.{u} k
  have h : ConeEquiv (atPt (Degree.model.{u} k)) (sphere k) := homeoEquiv e he
  obtain ⟨s⟩ := ((fibreModel p k hp x).shift ops c).targetIso ops (sphere a)
  obtain ⟨t⟩ := (h.shift ops c).targetIso ops (sphere a)
  have small : Subsingleton (Stable (sphere.{u} a) (stage (sphere k) c) ∅) := by
    unfold sphere
    rw [flatten]
    exact sphereStableZero _ _ (by unfold a c; omega)
  exact ⟨fun z w => (s.trans t).injective (small.elim _ _)⟩

open P202.Cellular in
theorem collapseLift [CWStructure X] [Finite (Σ j, Cell X j)] [Nonempty X]
    (n : ℕ) (hp : Spherical p k) (op : Orientation p k) :
    Function.Surjective ((thom p k).target.f (-↑n) (-↑n)) := by
  let x := Classical.arbitrary X
  exact skeletonLift p k n x hp op (fibreConnective p k hp x)

end IndexGeometry.TOP08.CollapseComparison

noncomputable section
namespace IndexGeometry.TOP08.CollapseComparison.Product
open P202.Cellular Set Topology
universe u
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (X : Type u) [TopologicalSpace X] [CWStructure X]
abbrev Labels := Σ i, Cell X i
abbrev Index (m : ℕ) := {z : Labels X × Labels X // m = z.1.1 + z.2.1}
variable {X} {m : ℕ} (c : Index X m)

def combine := (JointTopology.Bundles.Grass.Schubert.disk_product c.property).choose

def chart : C(Disk m,X × X) :=
  ((characteristic X _ c.val.1.2).prodMap (characteristic X _ c.val.2.2)).comp
    ⟨(combine c).symm,(combine c).symm.continuous⟩

@[instance_reducible] def cells (X : Type u) [TopologicalSpace X] [CWStructure X] : CellStructure (X × X) where
  Cell := Index X
  characteristic _ := chart

local instance productCells : CellStructure (X × X) := cells X

lemma splitInterior (z : Disk m) : ‖z.val‖ < 1 ↔
    ‖((combine c).symm z).1.val‖ < 1 ∧ ‖((combine c).symm z).2.val‖ < 1 := by
  have h := (JointTopology.Bundles.Grass.Schubert.disk_product c.property).choose_spec
    ((combine c).symm z).1 ((combine c).symm z).2
  change ‖(combine c ((combine c).symm z)).val‖ < 1 ↔ _ at h
  rwa [Homeomorph.apply_symm_apply] at h

lemma interiorNorm {j : ℕ} (x : OpenDisk j) :
    ‖(interiorInclusion j x).val‖ < 1 := by
  simpa only [interiorInclusion,Metric.mem_ball,dist_zero_right] using x.property

def inside {j : ℕ} (x : Disk j) (h : ‖x.val‖ < 1) : OpenDisk j :=
  ⟨x.val,by simpa only [Metric.mem_ball,dist_zero_right] using h⟩

def interiors : OpenDisk m ≃ₜ (OpenDisk c.val.1.1 × OpenDisk c.val.2.1) where
  toFun x :=
    (inside _ (((splitInterior c _).mp (interiorNorm x)).1),
     inside _ (((splitInterior c _).mp (interiorNorm x)).2))
  invFun y := inside (combine c (interiorInclusion _ y.1,interiorInclusion _ y.2)) (by
    rw [splitInterior c,Homeomorph.symm_apply_apply]
    exact ⟨interiorNorm _,interiorNorm _⟩)
  left_inv x := by
    apply Subtype.ext
    change (combine c ((combine c).symm (interiorInclusion m x))).val = x.val
    rw [Homeomorph.apply_symm_apply]; rfl
  right_inv y := by
    have e := (combine c).symm_apply_apply (interiorInclusion _ y.1,interiorInclusion _ y.2)
    exact Prod.ext (Subtype.ext (congrArg (fun z => z.1.val) e))
      (Subtype.ext (congrArg (fun z => z.2.val) e))
  continuous_toFun := by
    have h := (combine c).symm.continuous.comp
      (show Continuous (interiorInclusion m) from continuous_subtype_val.subtype_mk _)
    exact (h.fst.subtype_val.subtype_mk _).prodMk (h.snd.subtype_val.subtype_mk _)
  continuous_invFun := by
    have h (j) : Continuous (interiorInclusion j) := continuous_subtype_val.subtype_mk _
    exact ((combine c).continuous.comp ((h _).prodMap (h _))).subtype_val.subtype_mk _

lemma embedding : IsEmbedding (interiorMap (X × X) m c) :=
  ((CWStructure.interior_embedding _ c.val.1.2).prodMap
    (CWStructure.interior_embedding _ c.val.2.2)).comp (interiors c).isEmbedding

lemma open_eq : openCell (X × X) m c =
    openCell X _ c.val.1.2 ×ˢ openCell X _ c.val.2.2 := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨(interiors c x).1,rfl⟩,⟨(interiors c x).2,rfl⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    obtain ⟨w,e⟩ := (interiors c).surjective (x,y)
    refine ⟨w,Prod.ext ?_ ?_⟩
    · exact (congrArg (interiorMap X _ c.val.1.2) (congrArg Prod.fst e)).trans hx
    · exact (congrArg (interiorMap X _ c.val.2.2) (congrArg Prod.snd e)).trans hy

def unpack (a : Σ m, Index X m) : Labels X × Labels X := a.2.val

lemma unpack_injective : Function.Injective (unpack (X := X)) := by
  rintro ⟨i,⟨a,ha⟩⟩ ⟨j,⟨b,hb⟩⟩ h
  change a = b at h
  subst b i j
  rfl

lemma unique {z : X} {a b : Labels X}
    (ha : z ∈ openCell X a.1 a.2) (hb : z ∈ openCell X b.1 b.2) : a = b := by
  by_contra e
  exact disjoint_left.mp (CWStructure.disjoint_interiors (mem_univ a) (mem_univ b) e) ha hb

lemma disjointCells : (univ : Set (Σ n, Cell (X × X) n)).PairwiseDisjoint
    (fun c => openCell (X × X) c.1 c.2) := by
  intro a _ b _ h
  apply disjoint_left.mpr
  intro z ha hb
  dsimp only at ha hb
  rw [open_eq] at ha hb
  exact h (unpack_injective (Prod.ext (unique ha.1 hb.1) (unique ha.2 hb.2)))

lemma locate (x : X) : ∃ a : Labels X, x ∈ openCell X a.1 a.2 := by
  have hx : x ∈ ⋃ n, ⋃ c : Cell X n, openCell X n c := by rw [CWStructure.cover]; trivial
  obtain ⟨n,c,h⟩ := mem_iUnion₂.mp hx
  exact ⟨⟨n,c⟩,h⟩

lemma cover : ⋃ n, ⋃ c : Cell (X × X) n, openCell (X × X) n c = univ := by
  apply eq_univ_of_forall
  rintro ⟨x,y⟩
  obtain ⟨a,ha⟩ := locate x
  obtain ⟨b,hb⟩ := locate y
  exact mem_iUnion₂.mpr ⟨a.1+b.1,⟨(a,b),rfl⟩,by rw [open_eq]; exact ⟨ha,hb⟩⟩

lemma dimension (a : Labels X) (x : Disk a.1) :
    ∃ b : Labels X, characteristic X a.1 a.2 x ∈ openCell X b.1 b.2 ∧
      b.1 ≤ a.1 ∧ (b.1 = a.1 → ‖x.val‖ < 1) := by
  have h : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
  rcases h.lt_or_eq with h|h
  · exact ⟨a,⟨inside x h,rfl⟩,le_rfl,fun _ => h⟩
  let w : Sphere a.1 := ⟨x.val,by simpa only [Metric.mem_sphere,dist_zero_right] using h⟩
  obtain ⟨j,hj,u⟩ := mem_iUnion₂.mp (CWStructure.boundary_lands a.1 a.2 (mem_univ w))
  obtain ⟨b,hb⟩ := mem_iUnion.mp u
  exact ⟨⟨j,b⟩,hb,hj.le,fun e => (hj.ne e).elim⟩

lemma lands : MapsTo (boundaryMap (X × X) m c) univ (skeletonLT (X × X) m) := by
  intro z _
  let t := (combine c).symm (boundaryInclusion m z)
  obtain ⟨a,ha,la,ia⟩ := dimension c.val.1 t.1
  obtain ⟨b,hb,lb,ib⟩ := dimension c.val.2 t.2
  have h : a.1+b.1 < m := by
    have eq := c.property
    by_contra! e
    have h := (splitInterior c (boundaryInclusion m z)).mpr ⟨ia (by omega),ib (by omega)⟩
    exact h.ne (by simpa only [boundaryInclusion,Metric.mem_sphere,dist_zero_right] using z.property)
  exact mem_iUnion₂.mpr ⟨_,h,mem_iUnion.mpr ⟨⟨(a,b),rfl⟩,by rw [open_eq]; exact ⟨ha,hb⟩⟩⟩

variable [Finite (Σ n, Cell X n)]

omit [Finite (Σ n, Cell X n)] in
lemma coverAt (z : X × X) : ∃ i : Σ n, Cell (X × X) n, z ∈ openCell (X × X) i.1 i.2 := by
  obtain ⟨m,c,h⟩ := mem_iUnion₂.mp ((cover (X := X)).symm ▸ mem_univ z :
    z ∈ ⋃ m, ⋃ c : Cell (X × X) m, openCell (X × X) m c)
  exact ⟨⟨m,c⟩,h⟩

@[instance_reducible] def structureOnProduct (X : Type u) [TopologicalSpace X] [CWStructure X]
    [Finite (Σ n, Cell X n)] : CWStructure (X × X) := by
  classical
  letI : Finite (Σ n, Cell (X × X) n) := Finite.of_injective unpack unpack_injective
  letI := Fintype.ofFinite (Σ n, Cell (X × X) n)
  apply P202.Topology.cwStructureOfWeak (fun _ c => embedding c) disjointCells cover
    (fun _ c => lands c)
  · intro n c
    refine ⟨Finset.univ,fun z _ => ?_⟩
    obtain ⟨a,h⟩ := coverAt z
    exact mem_iUnion₂.mpr ⟨a,Finset.mem_univ _,h⟩
  · intro B
    refine ⟨fun h n c => h.preimage (characteristic _ n c).continuous,?_⟩
    intro h
    let piece (a : Σ n, Cell (X × X) n) := characteristic (X × X) a.1 a.2 ''
      (characteristic (X × X) a.1 a.2 ⁻¹' B)
    have eq : B = ⋃ a, piece a := by
      ext z
      constructor
      · intro hz
        obtain ⟨a,x,rfl⟩ := coverAt z
        exact mem_iUnion.mpr ⟨a,interiorInclusion _ x,hz,rfl⟩
      · intro hz
        obtain ⟨a,x,hx,rfl⟩ := mem_iUnion.mp hz
        exact hx
    rw [eq]
    apply isClosed_iUnion_of_finite
    intro a
    let : CompactSpace (Disk a.1) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact ((h a.1 a.2).isCompact.image (characteristic _ _ _).continuous).isClosed

theorem diagonal :
    ∃ d : C(X,X × X), ((ContinuousMap.id X).prodMk (.id X)).Homotopic d ∧
    ∀ n : ℕ, ∀ x ∈ skeleton X n, ∃ i j : ℤ, i+j ≤ n ∧
      (d x).1 ∈ skeleton X i ∧ (d x).2 ∈ skeleton X j := by
  let := structureOnProduct X
  let A : Subcomplex X := ⟨fun _ => ∅,fun _ _ h => h.elim⟩
  have hA : A.carrier = ∅ := by simp [Subcomplex.carrier,A]
  obtain ⟨d,hd,⟨H⟩⟩ := JointTopology.relativeCellularApproximation_conditional A
    ((ContinuousMap.id X).prodMk (.id X)) (by intro i x hx; exact (show x ∈ (∅ : Set X) from hA ▸ hx.1).elim)
  refine ⟨d,⟨H.toHomotopy⟩,?_⟩
  intro n x hx
  obtain ⟨m,hm,hc⟩ := mem_iUnion₂.mp (hd n hx)
  obtain ⟨c,h⟩ := mem_iUnion.mp hc
  change Index X m at c
  change d x ∈ openCell (X × X) m c at h
  rw [open_eq] at h
  refine ⟨c.val.1.1,c.val.2.1,?_,mem_iUnion₂.mpr ⟨_,le_rfl,mem_iUnion.mpr ⟨_,h.1⟩⟩,
    mem_iUnion₂.mpr ⟨_,le_rfl,mem_iUnion.mpr ⟨_,h.2⟩⟩⟩
  have := c.property
  omega

end IndexGeometry.TOP08.CollapseComparison.Product

namespace IndexGeometry.TOP08.CollapseComparison
open P202.Cellular CellPages.SectionIncidence ThomFamily FibreEvaluationSpec
open scoped unitInterval
universe u
variable (X : TopCat.{u}) [CWStructure X] [Finite (Σ j, Cell X j)] (n : ℕ)

theorem skeletalDiagonal :
    ∃ d₁ d₂ : C(sk X n,X), productSkeleton d₁ d₂ n ∧
      (inclusion X n).Homotopic d₁ ∧ (inclusion X n).Homotopic d₂ := by
  obtain ⟨d,⟨H⟩,hd⟩ := Product.diagonal (X := X)
  let K := H.compContinuousMap (inclusion X n)
  exact ⟨⟨fun z => (d z.val).1,(d.continuous.comp continuous_subtype_val).fst⟩,
    ⟨fun z => (d z.val).2,(d.continuous.comp continuous_subtype_val).snd⟩,
    fun w => hd n w.val w.property,
    ⟨⟨⟨fun z => (K z).1,K.continuous.fst⟩,fun z => congrArg Prod.fst (K.apply_zero z),
      fun z => congrArg Prod.fst (K.apply_one z)⟩⟩,
    ⟨⟨⟨fun z => (K z).2,K.continuous.snd⟩,fun z => congrArg Prod.snd (K.apply_zero z),
      fun z => congrArg Prod.snd (K.apply_one z)⟩⟩⟩

section Motion
open SectionModel
variable {W Y : TopCat.{u}} {P E : Sectioned Y}
abbrev cylinder (W : TopCat.{u}) := TopCat.of (I × W)
variable {ι d₁ d₂ : C(W,Y)}

def follow (H : ι.Homotopy d₁) : C(cylinder W,Y) := H.toContinuousMap
def start (ι : C(W,Y)) : C(cylinder W,Y) := ⟨fun z => ι z.2,ι.continuous.comp continuous_snd⟩

def outward (H : ι.Homotopy d₁) : Journey (start ι) (follow H) where
  d := ⟨Prod.fst,continuous_fst⟩
  H := ⟨fun z => H (z.1,z.2.2),H.continuous.comp (continuous_fst.prodMk continuous_snd.snd)⟩
  start _ := H.apply_zero _
  stop _ := rfl

def earlier (s t : I) : I :=
  ⟨max ((t : ℝ) - s) 0, le_max_right _ _,max_le ((sub_le_self _ s.property.1).trans t.property.2)
    zero_le_one⟩

def inward (H : ι.Homotopy d₁) : Journey (follow H) (start ι) where
  d := ⟨Prod.fst,continuous_fst⟩
  H := ⟨fun z => H (earlier z.1 z.2.1,z.2.2),by unfold earlier; fun_prop⟩
  start z := by
    have h : earlier 0 z.1 = z.1 := Subtype.ext (by
      change max ((z.1 : ℝ) - 0) 0 = _
      rw [sub_zero,max_eq_left z.1.property.1])
    change H (earlier 0 z.1,z.2) = _
    rw [h]; rfl
  stop z := by
    have h : earlier z.1 z.1 = 0 := Subtype.ext (by simp [earlier])
    change H (earlier z.1 z.1,z.2) = _
    rw [h]; exact H.apply_zero _

/-- One choice of motion for the entire homotopy, shared by all columns.
It moves P to the second component, then moves E back to the source
point and out to the first component. -/
structure Transport (P E : Sectioned Y) (H : ι.Homotopy d₁) (K : ι.Homotopy d₂) where
  input : Motion (outward K) P
  back : Motion (inward K) E
  output : Motion (outward H) E

namespace Transport
variable {H : ι.Homotopy d₁} {K : ι.Homotopy d₂} (T : Transport P E H K)
theorem exists_of_mobile [LocallyCompactSpace W] (m : Mobile P) (l : Mobile E)
    (H : ι.Homotopy d₁) (K : ι.Homotopy d₂) : Nonempty (Transport P E H K) := by
  let : LocallyCompactSpace (cylinder W) := inferInstanceAs (LocallyCompactSpace (I × W))
  exact ⟨⟨(m (outward K)).some,(l (inward K)).some,(l (outward H)).some⟩⟩

def inFamily : C(I × (rebase ι P).total,P.total) :=
  ⟨fun z => T.input.move ⟨((z.1,z.2.val.1),z.2.val.2),z.2.property⟩,
    T.input.move.continuous.comp (((continuous_fst.prodMk continuous_snd.subtype_val.fst).prodMk
      continuous_snd.subtype_val.snd).subtype_mk _)⟩

lemma inputOver (t : I) (z : (rebase ι P).total) :
    P.proj (T.inFamily (t,z)) = K (t,z.val.1) :=
  T.input.proj ⟨((t,z.val.1),z.val.2),z.property⟩

lemma inputSec (t : I) (w : W) :
    T.inFamily (t,(rebase ι P).sec w) = P.sec (K (t,w)) :=
  T.input.sec (t,w)

def outFamily : C(Graph (follow K) E.proj,E.total) :=
  ⟨fun z => T.output.move ⟨(z.val.1,T.back.move z),(T.back.proj z).symm⟩,
    T.output.move.continuous.comp ((continuous_subtype_val.fst.prodMk
      T.back.move.continuous).subtype_mk (fun z => (T.back.proj z).symm))⟩

lemma outputOver (z : Graph (follow K) E.proj) :
    E.proj (T.outFamily z) = H z.val.1 :=
  T.output.proj ⟨(z.val.1,T.back.move z),(T.back.proj z).symm⟩

lemma outputSec (z : Graph (follow K) E.proj) (h : z.val.2 = E.sec (K z.val.1)) :
    T.outFamily z = E.sec (H z.val.1) := by
  have e : T.back.move z = E.sec (ι z.val.1.2) :=
    (congrArg T.back.move (show z = ⟨(z.val.1,E.sec (follow K z.val.1)),(E.law _).symm⟩ from
      Subtype.ext (Prod.ext rfl h))).trans (T.back.sec z.val.1)
  apply Eq.trans _ (T.output.sec z.val.1)
  apply congrArg T.output.move
  exact Subtype.ext (Prod.ext rfl e)

def moving (s : Maps P E) : C(I × (rebase ι P).total,E.total) :=
  ⟨fun z => T.outFamily ⟨((z.1,z.2.val.1),s.map (T.inFamily z)),
    ((s.over _).trans (T.inputOver z.1 z.2)).symm⟩,
    T.outFamily.continuous.comp (((continuous_fst.prodMk continuous_snd.subtype_val.fst).prodMk
      (s.map.continuous.comp T.inFamily.continuous)).subtype_mk
        (fun z => ((s.over _).trans (T.inputOver z.1 z.2)).symm))⟩

lemma initial (s : Maps P E) (z : (rebase ι P).total) :
    T.moving s (0,z) = s.map z.val.2 := by
  have e : T.inFamily (0,z) = z.val.2 :=
    T.input.fixed ⟨((0,z.val.1),z.val.2),z.property⟩ rfl
  let y : Graph (follow K) E.proj := ⟨((0,z.val.1),s.map (T.inFamily (0,z))),
    ((s.over _).trans (T.inputOver 0 z)).symm⟩
  exact (T.output.fixed ⟨(y.val.1,T.back.move y),(T.back.proj y).symm⟩ rfl).trans
    ((T.back.fixed y rfl).trans (congrArg s.map e))

lemma axis (s : Maps P E) (t : I) (w : W) :
    T.moving s (t,(rebase ι P).sec w) = E.sec (H (t,w)) :=
  T.outputSec _ ((congrArg s.map (T.inputSec t w)).trans (s.based _))

open JointGeometry.Spectra.Specs ThomFamilies
def endpoint (s : Maps P E) : C((rebase ι P).total,E.total) :=
  ⟨fun z => T.moving s (1,z),(T.moving s).continuous.comp (continuous_const.prodMk continuous_id)⟩

lemma endpointOver (s : Maps P E) (z : (rebase ι P).total) :
    E.proj (T.endpoint s z) = d₁ z.val.1 :=
  (T.outputOver ⟨((1,z.val.1),s.map (T.inFamily (1,z))),
    ((s.over _).trans (T.inputOver 1 z)).symm⟩).trans (H.apply_one _)

def diagonalMap (s : Maps P E) : BasedMap (rebase ι P).reduced E.reduced :=
  descend _ (E.collapse.comp (T.endpoint s)) fun w =>
    (congrArg E.collapse (T.axis s 1 w)).trans (section_mk E _)

def forgetBase (P : Sectioned Y) (ι : C(W,Y)) : BasedMap (rebase ι P).reduced P.reduced :=
  descend _ (P.collapse.comp (rebaseChange ι P).down) fun w => section_mk P (ι w)

/-- Shortening both paths gives ordinary quotient evaluation at time zero. -/
theorem totalHomotopy (s : Maps P E) :
    ((FibreEvaluation.induced s).comp (forgetBase P ι)).hom.HomotopicRel
      (T.diagonalMap s).hom {(rebase ι P).reduced.point} := by
  let D := rebase ι P
  let v := plusInterval (Z := D.total) (U := E.reduced.space)
    (E.collapse.comp (T.moving s)) E.reduced.point
  let w : C(I × D.reduced,E.reduced) := liftInterval (r := D.SectionRel) v (by
    intro t _ _ h
    cases h with
    | sectionPt x => exact (congrArg E.collapse (T.axis s t x)).trans (section_mk E _))
  refine ⟨⟨⟨w,?_,?_⟩,?_⟩⟩
  · exact sectionInd D rfl (fun z => congrArg E.collapse (T.initial s z))
  · exact sectionInd D rfl (fun _ => rfl)
  · rintro i _ (rfl : _ = D.reduced.point)
    rfl

lemma endpointZero (s : Maps P E) (z : (rebase ι P).total)
    (hs : s.map (T.inFamily (1,z)) = E.sec (d₂ z.val.1)) :
    T.endpoint s z = E.sec (d₁ z.val.1) := by
  let y : Graph (follow K) E.proj := ⟨((1,z.val.1),s.map (T.inFamily (1,z))),
    ((s.over _).trans (T.inputOver 1 z)).symm⟩
  exact (T.outputSec y (hs.trans (congrArg E.sec (K.apply_one _).symm))).trans
    (congrArg E.sec (H.apply_one _))

def includePart (E : Sectioned Y) (B : Set Y) :
    BasedMap (restrict E B).reduced E.reduced :=
  descend _ (E.collapse.comp ⟨Subtype.val,continuous_subtype_val⟩) fun x => section_mk E x.val

/-- A strict section vanishing over the old skeleton gives a map
to the reversed filtration stage before taking a further quotient. -/
theorem filtered [CWStructure Y] [Finite (Σ j, Cell Y j)] (n p : ℤ)
    (h : productSkeleton d₁ d₂ n) (s : Maps P E)
    (hs : ∀ z, P.proj z ∈ skeleton Y (p-1) → s.map z = E.sec (P.proj z)) :
    ∃ g : BasedMap (rebase ι P).reduced (restrict E (skeleton Y (n-p))).reduced,
      (includePart E _).comp g = T.diagonalMap s ∧
      (∀ z : (rebase ι P).total, d₂ z.val.1 ∈ skeleton Y (p-1) →
        g ((rebase ι P).collapse z) = (restrict E (skeleton Y (n-p))).reduced.point) ∧
      ∀ (z : (rebase ι P).total) (hz : d₁ z.val.1 ∈ skeleton Y (n-p)),
        g ((rebase ι P).collapse z) = (restrict E (skeleton Y (n-p))).collapse
          ⟨T.endpoint s z,(T.endpointOver s z).symm ▸ hz⟩ := by
  classical
  let D := rebase ι P
  let B := skeleton Y (n-p)
  let R := restrict E B
  let A : Set D.total := {z | d₁ z.val.1 ∈ B}
  let C' : Set D.total := {z | d₂ z.val.1 ∈ skeleton Y (p-1)}
  have cov : A ∪ C' = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨i,j,ij,hi,hj⟩ := h z.val.1
    have mono {a b : ℤ} (e : a ≤ b) : skeleton Y a ⊆ skeleton Y b := by
      intro x hx
      obtain ⟨k,hk,hc⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨k,hk.trans e,hc⟩
    by_cases e : i ≤ n-p
    · exact .inl (mono e hi)
    exact .inr (mono (by omega) hj)
  let l : C(A,R.total) :=
    ⟨fun z => ⟨T.endpoint s z.val,(T.endpointOver s z.val).symm ▸ z.property⟩,
      ((T.endpoint s).continuous.comp continuous_subtype_val).subtype_mk
        (fun z => (T.endpointOver s z.val).symm ▸ z.property)⟩
  let f : D.total → R.reduced := fun z =>
    if hz : z ∈ A then R.collapse (l ⟨z,hz⟩) else R.reduced.point
  have fa (z : A) : f z.val = R.collapse (l z) := dite_eq_left z.property
  have kill (z : D.total) (hz : T.endpoint s z = E.sec (d₁ z.val.1)) :
      f z = R.reduced.point := by
    by_cases ha : z ∈ A
    · exact (fa ⟨z,ha⟩).trans ((congrArg R.collapse (show l ⟨z,ha⟩ = R.sec
        ⟨d₁ z.val.1,ha⟩ from Subtype.ext hz)).trans (section_mk R _))
    exact dite_eq_right ha
  have zero (z : D.total) (hz : z ∈ C') : T.endpoint s z = E.sec (d₁ z.val.1) := by
    have e := (T.inputOver 1 z).trans (K.apply_one _)
    exact T.endpointZero s z ((hs _ (e.symm ▸ hz)).trans (congrArg E.sec e))
  have cf : Continuous f := by
    have ca : ContinuousOn f A := continuousOn_iff_continuous_domRestrict.mpr
      ((R.collapse.continuous.comp l.continuous).congr fun z => (fa z).symm)
    have cb : ContinuousOn f C' := continuousOn_const.congr (fun z hz => kill z (zero z hz))
    apply continuousOn_univ.mp
    rw [← cov]
    exact ca.union_of_isClosed cb
      ((FibreFilteredPairing.closedSkeleton Y _).preimage (d₁.continuous.comp D.proj.continuous))
      ((FibreFilteredPairing.closedSkeleton Y _).preimage (d₂.continuous.comp D.proj.continuous))
  let g := descend D (U := R.reduced) ⟨f,cf⟩ fun w => kill _
    ((T.axis s 1 w).trans (congrArg E.sec (H.apply_one w)))
  refine ⟨g,?_,fun z hz => kill z (zero z hz),fun z hz => fa ⟨z,hz⟩⟩
  apply BasedMap.ext
  intro a; induction a using sectionInd D with
  | pt => rfl
  | mk z =>
    change includePart E B (f z) = E.collapse (T.endpoint s z)
    by_cases hz : z ∈ A
    · rw [show f z = _ from fa ⟨z,hz⟩]; rfl
    have hc : z ∈ C' := ((show z ∈ A ∪ C' by rw [cov]; trivial)).resolve_left hz
    rw [kill z (zero z hc),zero z hc,section_mk]
    rfl


variable [CWStructure Y] [Finite (Σ j, Cell Y j)]
def project (E : Sectioned Y) (n p : ℤ) :
    BasedMap (restrict E (skeleton Y (n-p))).reduced (layerSpace E n p) :=
  descend _ (insertLayer E n p) (fun x => Quot.sound (.zero _ (.inr ⟨x.val,rfl⟩)))

def oldPart (Y : TopCat.{u}) [CWStructure Y] (p : ℤ) : Set (skeleton Y p) :=
  {x | x.val ∈ skeleton Y (p-1)}

def value (p : ℤ)
    (s : MapRel (restrict P (skeleton Y p)) (restrict E (skeleton Y p)) (oldPart Y p))
    (z : (rebase ι P).total) (hz : d₂ z.val.1 ∈ skeleton Y p) : E.total :=
  (s.map ⟨T.inFamily (1,z),by rw [inputOver,K.apply_one]; exact hz⟩).val

omit [Finite (Σ j, Cell Y j)] in
lemma valueOver (p : ℤ)
    (s : MapRel (restrict P (skeleton Y p)) (restrict E (skeleton Y p)) (oldPart Y p))
    (z : (rebase ι P).total) (hz : d₂ z.val.1 ∈ skeleton Y p) :
    E.proj (T.value p s z hz) = K (1,z.val.1) :=
  (congrArg Subtype.val (s.over ⟨T.inFamily (1,z),by rw [inputOver,K.apply_one]; exact hz⟩)).trans
    (T.inputOver 1 z)

def localOutput (p : ℤ)
    (s : MapRel (restrict P (skeleton Y p)) (restrict E (skeleton Y p)) (oldPart Y p))
    (z : (rebase ι P).total) (hz : d₂ z.val.1 ∈ skeleton Y p) : E.total :=
  T.outFamily ⟨((1,z.val.1),T.value p s z hz),(T.valueOver p s z hz).symm⟩

omit [Finite (Σ j, Cell Y j)] in
lemma localOver (p : ℤ)
    (s : MapRel (restrict P (skeleton Y p)) (restrict E (skeleton Y p)) (oldPart Y p))
    (z : (rebase ι P).total) (hz : d₂ z.val.1 ∈ skeleton Y p) :
    E.proj (T.localOutput p s z hz) = d₁ z.val.1 :=
  (T.outputOver ⟨((1,z.val.1),T.value p s z hz),(T.valueOver p s z hz).symm⟩).trans
    (H.apply_one _)

def LayerFormula (n p : ℤ)
    (s : MapRel (restrict P (skeleton Y p)) (restrict E (skeleton Y p)) (oldPart Y p))
    (g : BasedMap (rebase ι P).reduced (layerSpace E n p)) : Prop :=
  (∀ z ∈ old (rebase ι P) d₁ d₂ n p, g ((rebase ι P).collapse z) =
    (layerSpace E n p).point) ∧
  ∀ z : rectangle (rebase ι P) d₁ d₂ n p, g ((rebase ι P).collapse z.val) =
    insertLayer E n p ⟨T.localOutput p s z.val z.property.2,
      (T.localOver p s z.val z.property.2).symm ▸ z.property.1⟩

theorem layer (n p : ℤ) (h : productSkeleton d₁ d₂ n)
    (s : MapRel (restrict P (skeleton Y p)) (restrict E (skeleton Y p)) (oldPart Y p)) :
    ∃ g, T.LayerFormula n p s g := by
  let D := rebase ι P
  let a : C(D.total,P.total) :=
    ⟨fun z => T.inFamily (1,z),T.inFamily.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let Z := {z : W × E.total // E.proj z.2 = d₂ z.1}
  let i : C(Z,Graph (follow K) E.proj) :=
    ⟨fun z => ⟨((1,z.val.1),z.val.2),(K.apply_one _).trans z.property.symm⟩,
      ((continuous_const.prodMk continuous_subtype_val.fst).prodMk
        continuous_subtype_val.snd).subtype_mk
          (fun z => (K.apply_one z.val.1).trans z.property.symm)⟩
  let b := T.outFamily.comp i
  have zero (z : Z) (hz : z.val.2 = E.sec (d₂ z.val.1)) : b z = E.sec (d₁ z.val.1) :=
    (T.outputSec (i z) (hz.trans (congrArg E.sec (K.apply_one _).symm))).trans
      (congrArg E.sec (H.apply_one _))
  obtain ⟨g,hg,r⟩ := transportedLayer D E d₁ d₂ n p h P a
    (fun z => (T.inputOver _ _).trans (K.apply_one _))
    (fun w => (T.inputSec _ _).trans (congrArg P.sec (K.apply_one _))) s b
    (fun z => (T.outputOver (i z)).trans (H.apply_one _)) zero
  refine ⟨g,hg,?_⟩
  intro z
  obtain ⟨y,_,hy,e⟩ := r z
  exact e.trans (congrArg (insertLayer E n p) (Subtype.ext hy))

omit [Finite (Σ j, Cell Y j)] in
lemma layer_unique (n p : ℤ) (h : productSkeleton d₁ d₂ n)
    (s : MapRel (restrict P (skeleton Y p)) (restrict E (skeleton Y p)) (oldPart Y p))
    {g g'} (a : T.LayerFormula n p s g) (b : T.LayerFormula n p s g') : g = g' := by
  apply BasedMap.ext
  intro x
  induction x using sectionInd (rebase ι P) with
  | pt => exact g.point_eq.trans g'.point_eq.symm
  | mk z =>
    have hz : z ∈ rectangle (rebase ι P) d₁ d₂ n p ∪ old (rebase ι P) d₁ d₂ n p := by
      rw [rectangleCover _ _ _ _ _ h]; trivial
    rcases hz with r|r
    · exact (a.2 ⟨z,r⟩).trans (b.2 ⟨z,r⟩).symm
    · exact (a.1 z r).trans (b.1 z r).symm


def strictRestriction (s : Maps P E) (p : ℤ)
    (hs : ∀ z, P.proj z ∈ skeleton Y (p-1) → s.map z = E.sec (P.proj z)) :
    MapRel (restrict P (skeleton Y p)) (restrict E (skeleton Y p)) (oldPart Y p) where
  map := (FilteredPairing.restrictMap s (skeleton Y p)).map
  «over» := (FilteredPairing.restrictMap s (skeleton Y p)).over
  based := (FilteredPairing.restrictMap s (skeleton Y p)).based
  vanishes z hz := Subtype.ext (hs z.val hz)

/-- For a section which does extend, projection of the filtered
evaluation to the quotient agrees with evaluation of the restriction. -/
theorem projection_square (n p : ℤ) (h : productSkeleton d₁ d₂ n) (s : Maps P E)
    (hs : ∀ z, P.proj z ∈ skeleton Y (p-1) → s.map z = E.sec (P.proj z))
    {u} (hu : T.LayerFormula n p (strictRestriction s p hs) u) :
    ∃ g : BasedMap (rebase ι P).reduced (restrict E (skeleton Y (n-p))).reduced,
      (includePart E _).comp g = T.diagonalMap s ∧ (project E n p).comp g = u := by
  obtain ⟨g,eq,zero,rep⟩ := T.filtered n p h s hs
  refine ⟨g,eq,T.layer_unique n p h _ ?_ hu⟩
  constructor
  · intro z hz
    change project E n p (g ((rebase ι P).collapse z)) = _
    rcases hz with hz|hz
    · have h₁ : d₁ z.val.1 ∈ skeleton Y (n-p) := by
        obtain ⟨j,hj,hc⟩ := Set.mem_iUnion₂.mp hz
        exact Set.mem_iUnion₂.mpr ⟨j,hj.trans (by omega),hc⟩
      rw [rep z h₁]
      apply Quot.sound
      apply LayerRel.zero
      exact .inl (by change E.proj (T.endpoint s z) ∈ _; rw [endpointOver]; exact hz)
    · rw [zero z hz]
      exact (project E n p).point_eq
  · intro z
    change project E n p (g ((rebase ι P).collapse z.val)) = _
    rw [rep z.val z.property.1]
    rfl

/-- Joint continuity uses only the two closed pieces. In particular
it applies when the parameter is a disk or an interval. -/
theorem layer_continuous {Z : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z]
    (n p : ℤ) (h : productSkeleton d₁ d₂ n)
    (s : Z → MapRel (restrict P (skeleton Y p)) (restrict E (skeleton Y p)) (oldPart Y p))
    (hs : Continuous fun w : Z × (restrict P (skeleton Y p)).total => (s w.1).map w.2)
    (g : Z → BasedMap (rebase ι P).reduced (layerSpace E n p))
    (hg : ∀ t, T.LayerFormula n p (s t) (g t)) :
    Continuous fun w : Z × (rebase ι P).reduced => g w.1 w.2 := by
  let D := rebase ι P
  let A : Set (Z × D.total) := Prod.snd ⁻¹' rectangle D d₁ d₂ n p
  let B : Set (Z × D.total) := Prod.snd ⁻¹' old D d₁ d₂ n p
  let f (w : Z × D.total) := g w.1 (D.collapse w.2)
  have ca : ContinuousOn f A := by
    let a (w : A) : (restrict P (skeleton Y p)).total :=
      ⟨T.inFamily (1,w.val.2),by rw [inputOver,K.apply_one]; exact w.property.2⟩
    have ha : Continuous a := (T.inFamily.continuous.comp
      (continuous_const.prodMk continuous_subtype_val.snd)).subtype_mk _
    let v (w : A) : Graph (follow K) E.proj :=
      ⟨((1,w.val.2.val.1),((s w.val.1).map (a w)).val),
        (T.valueOver p (s w.val.1) w.val.2 w.property.2).symm⟩
    have cw : Continuous (fun w : A => w.val.2.val.1) :=
      (show Continuous (fun z : D.total => z.val.1) from D.proj.continuous).comp
        (show Continuous (fun w : A => w.val.2) from continuous_subtype_val.snd)
    have hv : Continuous v :=
      ((continuous_const.prodMk cw).prodMk
        (continuous_subtype_val.comp (hs.comp (continuous_subtype_val.fst.prodMk ha)))).subtype_mk _
    let b (w : A) : upper E n p :=
      ⟨T.outFamily (v w),(T.localOver p (s w.val.1) w.val.2 w.property.2).symm ▸ w.property.1⟩
    have hb : Continuous b := (T.outFamily.continuous.comp hv).subtype_mk _
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((insertLayer E n p).continuous.comp hb).congr fun w =>
      ((hg w.val.1).2 ⟨w.val.2,w.property⟩).symm
  have cb : ContinuousOn f B := continuousOn_const.congr fun z hz => (hg z.1).1 z.2 hz
  have cf : Continuous f := by
    have c₁ := fun j => (FibreFilteredPairing.closedSkeleton Y j).preimage
      ((d₁.continuous.comp D.proj.continuous).comp (show Continuous (Prod.snd : Z × D.total → D.total) from continuous_snd))
    have c₂ := fun j => (FibreFilteredPairing.closedSkeleton Y j).preimage
      ((d₂.continuous.comp D.proj.continuous).comp (show Continuous (Prod.snd : Z × D.total → D.total) from continuous_snd))
    have cov : A ∪ B = Set.univ := by
      unfold A B
      rw [← Set.preimage_union,rectangleCover _ _ _ _ _ h,Set.preimage_univ]
    apply continuousOn_univ.mp
    rw [← cov]
    exact ca.union_of_isClosed cb ((c₁ _).inter (c₂ _)) ((c₁ _).union (c₂ _))
  apply isQuotientMap_quot_mk.continuous_lift_prod_right
  exact ((continuous_sumElim.2 ⟨cf,continuous_const⟩).comp
    Homeomorph.prodSumDistrib.continuous).congr (by
      rintro ⟨t,z|z⟩
      · rfl
      · exact (g t).point_eq.symm)

theorem layer_track (n p : ℤ) (h : productSkeleton d₁ d₂ n)
    {s t : MapRel (restrict P (skeleton Y p)) (restrict E (skeleton Y p)) (oldPart Y p)}
    (e : Track s t) {a b} (ha : T.LayerFormula n p s a) (hb : T.LayerFormula n p t b) :
    a.hom.HomotopicRel b.hom {(rebase ι P).reduced.point} := by
  obtain ⟨L,l,r,proj,sec,van⟩ := e
  let u (i : I) : MapRel (restrict P (skeleton Y p)) (restrict E (skeleton Y p)) (oldPart Y p) :=
    ⟨⟨fun z => L (i,z),L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      proj i,sec i,van i⟩
  choose g hg using fun i => T.layer n p h (u i)
  have h₀ : g 0 = a := T.layer_unique n p h s
    (by rw [← show u 0 = s from FibreStableCone.extMap l]; exact hg 0) ha
  have h₁ : g 1 = b := T.layer_unique n p h t
    (by rw [← show u 1 = t from FibreStableCone.extMap r]; exact hg 1) hb
  refine ⟨⟨⟨⟨fun z => g z.1 z.2,T.layer_continuous n p h u L.continuous g hg⟩,?_,?_⟩,?_⟩⟩
  · exact fun z => congrArg (fun f : BasedMap _ _ => f z) h₀
  · exact fun z => congrArg (fun f : BasedMap _ _ => f z) h₁
  · rintro i _ (rfl : _ = (rebase ι P).reduced.point)
    exact (g i).point_eq.trans a.point_eq.symm

omit [CWStructure Y] [Finite (Σ j, Cell Y j)] in
lemma includePart_injective (E : Sectioned Y) (B : Set Y) :
    Function.Injective (includePart E B) := by
  classical
  let R := restrict E B
  let f : E.total → R.reduced := fun z =>
    if h : E.proj z ∈ B then R.collapse ⟨z,h⟩ else R.reduced.point
  let F : E.total ⊕ (PUnit : Type u) → R.reduced := Sum.elim f (fun _ => R.reduced.point)
  have h : ∀ x y, E.SectionRel x y → F x = F y := by
    intro _ _ e
    cases e with
    | sectionPt x =>
      change f (E.sec x) = R.reduced.point
      by_cases hx : E.proj (E.sec x) ∈ B
      · exact (dite_eq_left hx).trans (section_mk R ⟨x,E.law x ▸ hx⟩)
      exact dite_eq_right hx
  let r : E.reduced → R.reduced := Quot.lift F h
  have left : Function.LeftInverse r (includePart E B) := by
    intro z
    induction z using sectionInd R with
    | pt => rfl
    | mk z => exact dite_eq_left z.property
  exact left.injective

omit [Finite (Σ j, Cell Y j)] in
lemma nested {a b : ℤ} (h : a ≤ b) : skeleton Y a ⊆ skeleton Y b := by
  intro x hx
  obtain ⟨k,hk,hc⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨k,hk.trans h,hc⟩

omit [CWStructure Y] [Finite (Σ j, Cell Y j)] in
lemma include_subspace (E : Sectioned Y) {A B : Set Y} (h : A ⊆ B)
    (z : (restrict E A).reduced) :
    includePart E B ((FilteredPairing.subspace E h).map z) = includePart E A z := by
  induction z using sectionInd (restrict E A) with
  | pt => rfl
  | mk z => rfl

omit [Finite (Σ j, Cell Y j)] in
lemma inclusion_square (n p : ℤ) (s : Maps P E)
    (g : BasedMap (rebase ι P).reduced (restrict E (skeleton Y (n-p))).reduced)
    (g' : BasedMap (rebase ι P).reduced (restrict E (skeleton Y (n-(p+1)))).reduced)
    (hg : (includePart E _).comp g = T.diagonalMap s)
    (hg' : (includePart E _).comp g' = T.diagonalMap s) (z : (rebase ι P).reduced) :
    (FilteredPairing.subspace E (nested (Y := Y) (show n-(p+1) ≤ n-p by omega))).map
      (g' z) = g z := by
  apply includePart_injective
  rw [include_subspace]
  exact congrArg (fun f : BasedMap _ _ => f z) (hg'.trans hg.symm)

/-- Parameterized evaluation into the smaller skeleton, including for
a lifted parameter disk before restricting to its boundary. -/
theorem filtered_continuous {Z : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z]
    (n p : ℤ) (h : productSkeleton d₁ d₂ n)
    (s : Z → Maps P E)
    (hs : Continuous fun w : Z × P.total => (s w.1).map w.2)
    (zero : ∀ t z, P.proj z ∈ skeleton Y (p-1) → (s t).map z = E.sec (P.proj z))
    (g : Z → BasedMap (rebase ι P).reduced (restrict E (skeleton Y (n-p))).reduced)
    (hg : ∀ t, (includePart E _).comp (g t) = T.diagonalMap (s t)) :
    Continuous fun w : Z × (rebase ι P).reduced => g w.1 w.2 := by
  let D := rebase ι P
  let R := restrict E (skeleton Y (n-p))
  let A : Set (Z × D.total) := {z | d₁ (D.proj z.2) ∈ skeleton Y (n-p)}
  let B : Set (Z × D.total) := {z | d₂ (D.proj z.2) ∈ skeleton Y (p-1)}
  let f (w : Z × D.total) := g w.1 (D.collapse w.2)
  have eq (w : Z × D.total) : includePart E _ (f w) = E.collapse (T.endpoint (s w.1) w.2) :=
    congrArg (fun b : BasedMap D.reduced E.reduced => b (D.collapse w.2)) (hg w.1)
  have ca : ContinuousOn f A := by
    have cw : Continuous (fun w : A => w.val.2.val.1) :=
      D.proj.continuous.comp (show Continuous (fun w : A => w.val.2) from continuous_subtype_val.snd)
    have ci : Continuous (fun w : A => T.inFamily (1,w.val.2)) :=
      T.inFamily.continuous.comp (continuous_const.prodMk continuous_subtype_val.snd)
    let v (w : A) : Graph (follow K) E.proj :=
      ⟨((1,w.val.2.val.1),(s w.val.1).map (T.inFamily (1,w.val.2))),
        (((s w.val.1).over _).trans (T.inputOver _ _)).symm⟩
    have hv : Continuous v :=
      ((continuous_const.prodMk cw).prodMk
        (hs.comp (continuous_subtype_val.fst.prodMk ci))).subtype_mk _
    let b (w : A) : R.total :=
      ⟨T.endpoint (s w.val.1) w.val.2,(T.endpointOver _ _).symm ▸ w.property⟩
    have hb : Continuous b := (T.outFamily.continuous.comp hv).subtype_mk _
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (R.collapse.continuous.comp hb).congr fun w =>
      includePart_injective E _ (eq w.val).symm
  have cb : ContinuousOn f B := by
    refine (continuousOn_const (c := R.reduced.point)).congr ?_
    intro z hz
    apply includePart_injective E (skeleton Y (n-p))
    have e := (T.inputOver 1 z.2).trans (K.apply_one _)
    have a := T.endpointZero (s z.1) z.2 ((zero _ _ (e.symm ▸ hz)).trans (congrArg E.sec e))
    exact (eq z).trans ((congrArg E.collapse a).trans (section_mk E _))
  have cf : Continuous f := by
    have cov : A ∪ B = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      obtain ⟨i,j,hij,hi,hj⟩ := h (D.proj z.2)
      by_cases e : i ≤ n-p
      · exact .inl (nested e hi)
      exact .inr (nested (by omega) hj)
    have c : Continuous (fun z : Z × D.total => D.proj z.2) :=
      D.proj.continuous.comp continuous_snd
    apply continuousOn_univ.mp
    rw [← cov]
    exact ca.union_of_isClosed cb
      ((FibreFilteredPairing.closedSkeleton Y _).preimage (d₁.continuous.comp c))
      ((FibreFilteredPairing.closedSkeleton Y _).preimage (d₂.continuous.comp c))
  apply isQuotientMap_quot_mk.continuous_lift_prod_right
  exact ((continuous_sumElim.2 ⟨cf,continuous_const⟩).comp
    Homeomorph.prodSumDistrib.continuous).congr (by
      rintro ⟨t,z|z⟩
      · rfl
      · exact (g t).point_eq.symm)

/-- Evaluate a parameter disk of lifted sections together with its
boundary. The parameter is unchanged, so no reflection is inserted.
This also works for any locally compact parameter pair. -/
theorem relative_family {Z : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z]
    (B : Set Z) [LocallyCompactSpace B] (n p : ℤ) (h : productSkeleton d₁ d₂ n)
    (s : Z → Maps P E)
    (hs : Continuous fun w : Z × P.total => (s w.1).map w.2)
    (zero : ∀ t z, P.proj z ∈ skeleton Y (p-1) → (s t).map z = E.sec (P.proj z))
    (rim : ∀ t : B, ∀ z, P.proj z ∈ skeleton Y p → (s t.val).map z = E.sec (P.proj z)) :
    ∃ (g : Z → BasedMap (rebase ι P).reduced (restrict E (skeleton Y (n-p))).reduced)
      (b : B → BasedMap (rebase ι P).reduced (restrict E (skeleton Y (n-(p+1)))).reduced),
      (Continuous fun w : Z × (rebase ι P).reduced => g w.1 w.2) ∧
      (Continuous fun w : B × (rebase ι P).reduced => b w.1 w.2) ∧
      (∀ t, T.LayerFormula n p (strictRestriction (s t) p (zero t))
        ((project E n p).comp (g t))) ∧
      (∀ t : B, ∀ z, (FilteredPairing.subspace E
        (nested (Y := Y) (show n-(p+1) ≤ n-p by omega))).map (b t z) = g t.val z) ∧
      (∀ t, (includePart E _).comp (g t) = T.diagonalMap (s t)) ∧
      (∀ t : B, (includePart E _).comp (b t) = T.diagonalMap (s t.val)) := by
  choose u hu using fun t => T.layer n p h (strictRestriction (s t) p (zero t))
  choose g hg proj using fun t => T.projection_square n p h (s t) (zero t) (hu t)
  have rim' (t : B) : ∀ z, P.proj z ∈ skeleton Y (p+1-1) →
      (s t.val).map z = E.sec (P.proj z) := by rw [add_sub_cancel_right]; exact rim t
  choose b hb _ using fun t : B => T.filtered n (p+1) h (s t.val) (rim' t)
  exact ⟨g,b,T.filtered_continuous n p h s hs zero g hg,
    T.filtered_continuous n (p+1) h (fun t : B => s t.val)
      (hs.comp (continuous_fst.subtype_val.prodMk continuous_snd)) rim' b hb,
    fun t => by rw [proj]; exact hu t,
    fun t => T.inclusion_square n p _ _ _ (hg t.val) (hb t),hg,hb⟩
end Transport
end Motion

/-- One cellular approximation and homotopies for all suspension
heights and all filtration columns. -/
theorem motions {U V : TopCat.{u}} (p : C(U,X)) (q : C(V,X))
    (hp : Fibration p) (hq : Fibration q) :
    ∃ (d₁ d₂ : C(sk X n,X)) (H : (inclusion X n).Homotopy d₁)
      (K : (inclusion X n).Homotopy d₂), productSkeleton d₁ d₂ n ∧
      ∀ k l : ℕ, Nonempty (Transport (stage (fibreCone p) l) (stage (fibreCone q) k) H K) := by
  obtain ⟨d₁,d₂,h,⟨H⟩,⟨K⟩⟩ := skeletalDiagonal X n
  have compact : IsCompact (skeleton X n) := by
    rw [P202.Topology.skeletonIndexing]
    exact (ThomFamilies.Replacement.finiteStage X _).1
  have : CompactSpace (sk X n) := isCompact_iff_compactSpace.mp compact
  have : T2Space (sk X n) := inferInstanceAs (T2Space (skeleton X n))
  exact ⟨d₁,d₂,H,K,h,fun k l => Transport.exists_of_mobile
    (Mobile.stage (coneMobile p hp) l) (Mobile.stage (coneMobile q hq) k) H K⟩


open FibreEvaluation
open FibreEvaluation.Towers (ops)
open CollapseDualitySpec
open FibreStableCone (post)
attribute [local instance] FibreEvaluation.Pinch.stableGroup
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X} {U : TopCat.{u}} (p : C(U,X)) (k l : ℕ)
theorem allOnSkeleton [Nonempty X] (hp : Spherical p k) (op : Orientation p k) :
    ∀ a : thomPi p k n, a ∈ thomFil ops p k n n := by
  obtain ⟨d,e,t,_,_,_,ht⟩ := (thom p k).presents
  suffices ∀ a : thomPi p k (-(-(n : ℤ))), a ∈ thomFil ops p k (-(-(n : ℤ))) (-(-(n : ℤ))) by
    rwa [neg_neg] at this
  intro a
  obtain ⟨x,hx⟩ := collapseLift p k n hp op ((t (-(n : ℤ))).symm a)
  rw [← (thom p k).filtration (-↑n) (-↑n)]
  exact ⟨d _ _ x,(ht _ _ x).symm.trans
    ((congrArg (t (-(n : ℤ))) hx).trans ((t (-(n : ℤ))).apply_symm_apply a))⟩

def inputRank : thomPi p k n ≃+ classes (stage (fibreCone p) l) (n+k+l) := by
  rw [show n+k+l = n+l+k by omega]
  exact commonRank p l k n

theorem skeletalRepresentative [Nonempty X] (hp : Spherical p k) (op : Orientation p k)
    (a : classes (stage (fibreCone p) l) (n+k+l)) :
    ∃ b : thomPi (pull p (inclusion X n)) k n,
      inputRank n p k l
        (post ops (sphereSource (↑n+k))
          (ops.liftMap (ptMap (thomIn p (skeleton X n))) (-((n : ℤ)+k)).toNat) b) = a := by
  let r := inputRank n p k l
  obtain ⟨b,hb⟩ := allOnSkeleton n p k hp op (r.symm a)
  exact ⟨b,(congrArg r hb).trans (r.apply_symm_apply a)⟩
end IndexGeometry.TOP08.CollapseComparison

noncomputable section
namespace IndexGeometry.TOP08.CollapseComparison.Extension
open P202.Cellular CellPages CellPages.SectionIncidence ThomFamily FibreEvaluationSpec SectionModel
open Relative Detection
open scoped unitInterval
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {X : TopCat.{u}} [CWStructure X] {D E : Sectioned X} (f : Maps D E)

structure Partial (A : Set X) where
  path : C(I × part D A,E.total)
  start : ∀ z, path (0,z) = f.map z.val
  overBase : ∀ t z, E.proj (path (t,z)) = D.proj z.val
  axis : ∀ t z x, z.val = D.sec x → path (t,z) = E.sec x

variable {f} {n : ℕ}

def diskMap (f : Maps D E) (i : CellAt X n) :
    OverMap (chart n i) (Prism.Dom n (chart n i) D) E where
  val := ⟨fun z => f.map z.val.2,f.map.continuous.comp continuous_subtype_val.snd⟩
  proj z := (f.over _).trans z.property.symm
  sec y := f.based _

def oldPoint (D : Sectioned X) (i : CellAt X n) :
    C(Prism.Boundary n (chart n i) D,part D (lower X n)) :=
  ⟨fun z => ⟨z.val.val.2,z.val.property ▸ chartLower n i z.property⟩,
    continuous_subtype_val.subtype_val.snd.subtype_mk
      (fun z => z.val.property ▸ chartLower n i z.property)⟩

lemma extendDisk (m : Mobile D) (k : Mobile E)
    (H : Partial f (lower X n)) (i : CellAt X n) :
    ∃ G : C(I × (Prism.Dom n (chart n i) D).total,E.total),
      (∀ z, G (0,z) = f.map z.val.2) ∧
      (∀ t z, E.proj (G (t,z)) = D.proj z.val.2) ∧
      (∀ t z x, z.val.2 = D.sec x → G (t,z) = E.sec x) ∧
      ∀ t z, G (t,z.val) = H.path (t,oldPoint D i z) := by
  let b := H.path.comp ((ContinuousMap.id I).prodMap (oldPoint D i))
  obtain ⟨G,h₀,hp,hs,hr⟩ := Prism.extend n (chart n i) (diskMap f i) b
    (fun z => H.start (oldPoint D i z))
    (fun t z => (H.overBase t (oldPoint D i z)).trans z.val.property.symm)
    (fun t x => H.axis t (oldPoint D i (axisPoint _ _ x)) _ rfl) m k
  refine ⟨G,h₀,fun t z => (hp t z).trans z.property,?_,hr⟩
  intro t z x e
  have hx := z.property.trans ((congrArg D.proj e).trans (D.law x))
  have ez : z = (Prism.Dom n (chart n i) D).sec z.val.1 :=
    Subtype.ext (Prod.ext rfl (e.trans (congrArg D.sec hx.symm)))
  exact (congrArg (fun w => G (t,w)) ez).trans ((hs t _).trans (congrArg E.sec hx))

variable [Finite (Σ j, Cell X j)]
theorem oneStep (m : Mobile D) (k : Mobile E) (H : Partial f (lower X n)) :
    ∃ L : Partial f (SectionIncidence.upper X n),
      ∀ t z, L.path (t,⟨z.val,stepIncl n z.property⟩) = H.path (t,z) := by
  choose G st pr ax bd using extendDisk m k H
  let A := H.path.comp (onOld D n)
  let B := fun i => (G i).comp (onNew D n i)
  have hr (z) : timed D n z ∈ skeleton X n := inSkeleton D n z.2
  obtain ⟨L,⟨a,b⟩,_⟩ := attach (timed D n) n hr A B
    (fun i z hz => bd i z.val.2.1 ⟨(onNew D n i z).2,hz⟩)
  have laws (w : I × part D (SectionIncidence.upper X n)) :
      (w.1 = 0 → L w = f.map w.2.val) ∧ E.proj (L w) = D.proj w.2.val ∧
        ∀ x, w.2.val = D.sec x → L w = E.sec x := by
    revert w
    apply coverCases (timed D n) n hr
    · intro z
      rw [a]
      let y := (onOld D n z).2
      exact ⟨fun e => (congrArg (fun t => H.path (t,y)) e).trans (H.start y),
        H.overBase z.val.1 y,H.axis z.val.1 y⟩
    · intro i z
      rw [b]
      let y := (onNew D n i z).2
      exact ⟨fun e => (congrArg (fun t => G i (t,y)) e).trans (st i y),
        pr i z.val.2.1 y,ax i z.val.2.1 y⟩
  exact ⟨⟨L,fun z => (laws (0,z)).1 rfl,fun t z => (laws (t,z)).2.1,
    fun t z => (laws (t,z)).2.2⟩,fun t z => a ⟨(t,⟨z.val,stepIncl n z.property⟩),z.property⟩⟩

lemma raiseTo (m : Mobile D) (k : Mobile E) (H : Partial f (lower X n))
    (r : ℕ) (hr : n ≤ r) :
    ∃ L : Partial f (lower X r), ∀ t (z : part D (lower X n)) (w : part D (lower X r)),
      z.val = w.val → L.path (t,w) = H.path (t,z) := by
  induction r,hr using Nat.le_induction with
  | base =>
    exact ⟨H,fun t z w e => congrArg (fun a => H.path (t,a)) (Subtype.ext e.symm)⟩
  | succ r _ ih =>
    obtain ⟨J,eq⟩ := ih
    obtain ⟨L,hL⟩ := oneStep m k J
    have e : lower X (r+1) = SectionIncidence.upper X r := by
      unfold lower SectionIncidence.upper
      rw [Nat.cast_add,Nat.cast_one]
    rw [e]
    refine ⟨L,?_⟩
    intro t z w hw
    let y : part D (lower X r) := ⟨z.val,Transport.nested (by omega : (n:ℤ)-1 ≤ r-1) z.property⟩
    have ew : w = (⟨y.val,stepIncl r y.property⟩ : part D (SectionIncidence.upper X r)) :=
      Subtype.ext hw.symm
    rw [ew]
    exact (hL t y).trans (eq t z y rfl)

theorem extend (m : Mobile D) (k : Mobile E) (H : Partial f (lower X n)) :
    ∃ G : C(I × D.total,E.total),
      (∀ z, G (0,z) = f.map z) ∧
      (∀ t z, E.proj (G (t,z)) = D.proj z) ∧
      (∀ t x, G (t,D.sec x) = E.sec x) ∧
      ∀ t (z : part D (lower X n)), G (t,z.val) = H.path (t,z) := by
  obtain ⟨d,_,hd⟩ := ThomFamilies.Skeletal.dimension X
  let r := n+d.toNat+1
  obtain ⟨L,hL⟩ := raiseTo m k H r (by unfold r; omega)
  have full (z : D.total) : D.proj z ∈ lower X r :=
    hd _ (by unfold r; omega : d ≤ (r:ℤ)-1) _
  let b : C(D.total,part D (lower X r)) :=
    ⟨fun z => ⟨z,full z⟩,continuous_id.subtype_mk full⟩
  exact ⟨L.path.comp ((ContinuousMap.id I).prodMap b),fun z => L.start (b z),
    fun t z => L.overBase t (b z),fun t x => L.axis t (b (D.sec x)) x rfl,
    fun t z => hL t z (b z.val) rfl⟩

def partialOfTrivialization {A : Set X} (h : Trivialization f A) : Partial f A where
  path := h.H
  start := h.start
  overBase := h.over
  axis t z x e := by
    have hx : x ∈ A := (show D.proj z.val = x from
      (congrArg D.proj e).trans (D.law x)) ▸ z.property
    exact (congrArg (fun w => h.H (t,w)) (Subtype.ext e :
      (z : (restrict D A).total) = (restrict D A).sec ⟨x,hx⟩)).trans (h.axis t ⟨x,hx⟩)

def absolute {A : Set X} (g : MapRel D E A) : Maps D E :=
  ⟨g.map,g.over,g.based,fun _ h => False.elim h⟩

theorem strictify (m : Mobile D) (k : Mobile E) (h : Trivialization f (lower X n)) :
    ∃ g : MapRel D E (lower X n), ∃ G : C(I × D.total,E.total),
      (∀ z, G (0,z) = f.map z) ∧ (∀ z, G (1,z) = g.map z) ∧
      (∀ t z, E.proj (G (t,z)) = D.proj z) ∧
      (∀ t x, G (t,D.sec x) = E.sec x) ∧
      ∀ t z, G (t,z.val) = h.H (t,z) := by
  obtain ⟨G,h₀,hp,hs,hr⟩ := extend m k (partialOfTrivialization h)
  exact ⟨⟨⟨fun z => G (1,z),G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    hp 1,hs 1,fun z hz => (hr 1 ⟨z,hz⟩).trans (h.finish ⟨z,hz⟩)⟩,
    G,h₀,fun _ => rfl,hp,hs,hr⟩

theorem strictTrack (m : Mobile D) (k : Mobile E) (h : Trivialization f (lower X n)) :
    ∃ g : MapRel D E (lower X n), Track f (absolute g) := by
  obtain ⟨g,G,a,b,c,d,_⟩ := strictify m k h
  exact ⟨g,G,a,b,c,d,fun _ _ h => False.elim h⟩

open FibreSectionModel.Layer

def coneTrivialization {A : Set X} (v : Maps (obj D A) E) :
    Trivialization (FibreStableCone.comp v (includeBase D A)) A where
  H := v.map.comp (Relative.cylinder D A)
  start z := congrArg v.map (cc0 D A z)
  finish z := (congrArg v.map (cc1 D A z)).trans (v.based _)
  «over» t z := v.over (cc D A t z)
  axis t x := (congrArg v.map (cca D A t x)).trans (v.based _)

theorem flattenCone (m : Mobile D) (k : Mobile E)
    (v : Maps (obj D (lower X n)) E) :
    ∃ g : MapRel D E (lower X n), ∃ w : Maps (obj D (lower X n)) E,
      Track v w ∧ (∀ z, w.map ((includeBase D (lower X n)).map z) = g.map z) ∧
      ∀ t z, w.map (Relative.cylinder D (lower X n) (t,z)) = E.sec (D.proj z.val) := by
  let V : OverMap (ContinuousMap.id X) (obj D (lower X n)) E := ⟨v.map,v.over,v.based⟩
  obtain ⟨G,h₀,hp,hs,hc⟩ := extend m k (partialOfTrivialization (coneTrivialization v))
  obtain ⟨F,hF,⟨L⟩⟩ := straighten V G h₀ hp hs hc
  let W := flat F hF
  exact ⟨⟨F.val,F.proj,F.sec,fun z hz => hF ⟨z,hz⟩⟩,
    ⟨W.val,W.proj,W.sec,fun _ h => False.elim h⟩,
    ⟨L.H,L.start,L.stop,L.proj,L.sec,fun _ _ h => False.elim h⟩,
    fun _ => rfl,fun _ _ => rfl⟩

end IndexGeometry.TOP08.CollapseComparison.Extension

noncomputable section
namespace IndexGeometry.TOP08.CollapseComparison.Extension
open P202.Cellular CellPages CellPages.SectionIncidence ThomFamily FibreEvaluationSpec SectionModel
open Relative JointGeometry.Spectra.Specs
open scoped unitInterval
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{u}} {D E : Sectioned X} {Z : BasedSpace.{u}} {A : Set X}

def intoBase (A : Set X) : C(TopCat.of A,X) := ⟨Subtype.val,continuous_subtype_val⟩

def restrictionChange (D : Sectioned X) (A : Set X) :
    Change (intoBase A) D (restrict D A) where
  down := ⟨Subtype.val,continuous_subtype_val⟩
  proj _ := rfl
  sec _ := rfl
  up := ⟨fun z => ⟨z.val.2,z.property ▸ z.val.1.property⟩,
    continuous_subtype_val.snd.subtype_mk _⟩
  up_proj z := Subtype.ext z.property.symm
  down_up _ := rfl
  up_down _ := rfl

/-- A deformation of a based family as a map on the fibrewise smash. -/
theorem smashFamily (s : Z → Maps D E)
    (hs : Continuous fun w : Z × D.total => (s w.1).map w.2)
    (zero : ∀ z, (s Z.point).map z = E.sec (D.proj z))
    (c : C(I × Z,Z)) (c₀ : ∀ z, c (0,z) = Z.point) (c₁ : ∀ z, c (1,z) = z)
    (fix : ∀ t, c (t,Z.point) = Z.point) :
    ∃ G : C(I × (tensor D Z).total,E.total),
      (∀ z, G (0,z) = E.sec ((tensor D Z).proj z)) ∧
      (∀ t z, E.proj (G (t,z)) = (tensor D Z).proj z) ∧
      (∀ t x, G (t,(tensor D Z).sec x) = E.sec x) ∧
      ∀ b z, G (1,pair D Z (b,z)) = (s b).map z := by
  let a : C(X × I,E.total) := E.sec.comp ⟨Prod.fst,continuous_fst⟩
  let b : C((Z × D.total) × I,E.total) :=
    ⟨fun w => (s (c (w.2,w.1.1))).map w.1.2,
      hs.comp ((c.continuous.comp (continuous_snd.prodMk continuous_fst.fst)).prodMk
        continuous_fst.snd)⟩
  let g : C((tensor D Z).total,C(I,E.total)) := by
    refine ⟨Quot.lift (Sum.elim a.curry b.curry) ?_,continuous_quot_lift _
      (a.curry.continuous.sumElim b.curry.continuous)⟩
    intro _ _ h
    apply ContinuousMap.ext
    intro t
    cases h with
    | base z =>
      change (s (c (t,Z.point))).map z = _
      rw [fix]
      exact zero z
    | sec b x => exact (s (c (t,b))).based x
  refine ⟨g.uncurry.comp ⟨Prod.swap,continuous_swap⟩,?_,?_,fun _ _ => rfl,?_⟩
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨u,z⟩
      · rfl
      · change (s (c (0,u))).map z = _
        rw [c₀]
        exact zero z
  · intro t z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨u,z⟩
      · exact E.law x
      · exact (s (c (t,u))).over z
  · intro u z
    change (s (c (1,u))).map z = _
    rw [c₁]

variable [T2Space X] [LocallyCompactSpace (TopCat.of A)]

def readPart {U : Sectioned X} {V : Sectioned (TopCat.of A)}
    (e : Change (intoBase A) U V) : C(part U A,V.total) :=
  ⟨fun z => e.up ⟨(⟨U.proj z.val,z.property⟩,z.val),rfl⟩,
    e.up.continuous.comp ((((U.proj.continuous.comp continuous_subtype_val).subtype_mk
      fun z => z.property).prodMk continuous_subtype_val).subtype_mk _)⟩

theorem partialFamily
    (s : Z → Maps (restrict D A) (restrict E A))
    (hs : Continuous fun w : Z × (restrict D A).total => (s w.1).map w.2)
    (zero : ∀ z, (s Z.point).map z = (restrict E A).sec ((restrict D A).proj z))
    (c : C(I × Z,Z)) (c₀ : ∀ z, c (0,z) = Z.point) (c₁ : ∀ z, c (1,z) = z)
    (fix : ∀ t, c (t,Z.point) = Z.point) :
    ∃ H : Partial (FibreStableCone.nil (tensor D Z) E ∅) A,
      ∀ b (z : part D A), H.path (1,⟨pair D Z (b,z.val),z.property⟩) = ((s b).map z).val := by
  obtain ⟨G,st,hp,ha,hf⟩ := smashFamily s hs zero c c₀ c₁ fix
  let e := (restrictionChange D A).tensor Z
  let j := readPart e
  have hj (z : part (tensor D Z) A) :
      (tensor (restrict D A) Z).proj (j z) = (⟨(tensor D Z).proj z.val,z.property⟩ : A) :=
    e.up_proj _
  let L := (restrictionChange E A).down.comp (G.comp ((ContinuousMap.id I).prodMap j))
  refine ⟨⟨L,?_,?_,?_⟩,?_⟩
  · intro z
    exact congrArg Subtype.val ((st (j z)).trans (congrArg (restrict E A).sec (hj z)))
  · intro t z
    exact congrArg Subtype.val ((hp t (j z)).trans (hj z))
  · intro t z x hx
    have eq : (tensor D Z).proj z.val = x :=
      (congrArg (tensor D Z).proj hx).trans ((tensor D Z).law x)
    subst x
    let y : A := ⟨(tensor D Z).proj z.val,z.property⟩
    have h : j z = (tensor (restrict D A) Z).sec y :=
      Eq.trans (b := e.up ⟨(y,(tensor D Z).sec ((intoBase A) y)),((tensor D Z).law _).symm⟩)
        (congrArg e.up (Subtype.ext (Prod.ext rfl hx))) (e.up_sec y)
    change (G (t,j z)).val = _
    rw [h,ha]
    rfl
  · intro b z
    have h : j ⟨pair D Z (b,z.val),z.property⟩ = pair (restrict D A) Z (b,z) :=
      e.up_down (pair (restrict D A) Z (b,z))
    change (G (1,j _)).val = _
    rw [h,hf]

section
variable [CWStructure X] [Finite (Σ j, Cell X j)]

theorem liftFamily (m : Mobile D) (k : Mobile E) (n : ℕ)
    (s : Z → Maps (restrict D (lower X n)) (restrict E (lower X n)))
    (hs : Continuous fun w : Z × (restrict D (lower X n)).total => (s w.1).map w.2)
    (zero : ∀ z, (s Z.point).map z =
      (restrict E (lower X n)).sec ((restrict D (lower X n)).proj z))
    (c : C(I × Z,Z)) (c₀ : ∀ z, c (0,z) = Z.point) (c₁ : ∀ z, c (1,z) = z)
    (fix : ∀ t, c (t,Z.point) = Z.point) :
    ∃ v : Z → Maps D E, (Continuous fun w : Z × D.total => (v w.1).map w.2) ∧
      (∀ z, (v Z.point).map z = E.sec (D.proj z)) ∧
      ∀ b (z : part D (lower X n)), (v b).map z.val = ((s b).map z).val := by
  have hc : IsCompact (lower X n) := by
    obtain ⟨d,_,hd⟩ := ThomFamilies.Skeletal.dimension X
    have hu : IsCompact (skeleton X (↑d.toNat)) := by
      rw [P202.Topology.skeletonIndexing]
      exact (ThomFamilies.Replacement.finiteStage X _).1
    exact hu.of_isClosed_subset (FibreFilteredPairing.closedSkeleton X _)
      (fun x _ => hd _ (by omega : d ≤ (d.toNat:ℤ)) x)
  letI : CompactSpace (TopCat.of (lower X n)) := isCompact_iff_compactSpace.mp hc
  letI : T2Space (TopCat.of (lower X n)) := inferInstanceAs (T2Space (lower X n))
  obtain ⟨H,hH⟩ := partialFamily s hs zero c c₀ c₁ fix
  obtain ⟨G,_,hp,ha,hr⟩ := extend (m.tensor Z) k H
  let g : C(Z × D.total,E.total) :=
    ⟨fun z => G (1,pair D Z z),G.continuous.comp
      (continuous_const.prodMk (pair D Z).continuous)⟩
  let v : Z → Maps D E := fun b =>
    ⟨⟨fun z => g (b,z),g.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun z => hp 1 (pair D Z (b,z)),
      fun x => (congrArg (fun w => G (1,w)) (Quot.sound (Axis.sec b x : Axis D Z _ _))).trans
        (ha 1 x),fun _ h => False.elim h⟩
  exact ⟨v,g.continuous,fun z =>
    (congrArg (fun w => G (1,w)) (Quot.sound (Axis.base z : Axis D Z _ _))).trans (ha 1 _),
    fun b z => (hr 1 ⟨pair D Z (b,z.val),z.property⟩).trans (hH b z)⟩

theorem liftSkeleton (m : Mobile D) (k : Mobile E) (p : ℕ)
    (s : Z → Maps (restrict D (skeleton X p)) (restrict E (skeleton X p)))
    (hs : Continuous fun w : Z × (restrict D (skeleton X p)).total => (s w.1).map w.2)
    (zero : ∀ z, (s Z.point).map z =
      (restrict E (skeleton X p)).sec ((restrict D (skeleton X p)).proj z))
    (c : C(I × Z,Z)) (c₀ : ∀ z, c (0,z) = Z.point) (c₁ : ∀ z, c (1,z) = z)
    (fix : ∀ t, c (t,Z.point) = Z.point) :
    ∃ v : Z → Maps D E, (Continuous fun w : Z × D.total => (v w.1).map w.2) ∧
      (∀ z, (v Z.point).map z = E.sec (D.proj z)) ∧
      ∀ b (z : part D (skeleton X p)), (v b).map z.val = ((s b).map z).val := by
  have h : lower X (p+1) = skeleton X p := by
    unfold lower
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  revert s
  rw [← h]
  exact fun s hs zero => liftFamily m k (p+1) s hs zero c c₀ c₁ fix

open Transport

abbrev LayerSection (D E : Sectioned X) (p : ℤ) :=
  MapRel (restrict D (skeleton X p)) (restrict E (skeleton X p)) (oldPart X p)

theorem liftLayer (m : Mobile D) (k : Mobile E) (p : ℕ)
    (B : Set Z) (base : Z.point ∈ B)
    (s : Z → LayerSection D E p)
    (hs : Continuous fun w : Z × (restrict D (skeleton X p)).total => (s w.1).map w.2)
    (zero : ∀ b ∈ B, ∀ z, (s b).map z =
      (restrict E (skeleton X p)).sec ((restrict D (skeleton X p)).proj z))
    (c : C(I × Z,Z)) (c₀ : ∀ z, c (0,z) = Z.point) (c₁ : ∀ z, c (1,z) = z)
    (fix : ∀ t, c (t,Z.point) = Z.point) :
    ∃ (v : Z → Maps D E)
      (oldZero : ∀ b z, D.proj z ∈ skeleton X ((p:ℤ)-1) → (v b).map z = E.sec (D.proj z)),
      (Continuous fun w : Z × D.total => (v w.1).map w.2) ∧
      (∀ z, (v Z.point).map z = E.sec (D.proj z)) ∧
      (∀ b : B, ∀ z, D.proj z ∈ skeleton X p → (v b.val).map z = E.sec (D.proj z)) ∧
      ∀ b, strictRestriction (v b) p (oldZero b) = s b := by
  obtain ⟨v,hv,hb,he⟩ := liftSkeleton m k p (fun b => absolute (s b)) hs
    (zero _ base) c c₀ c₁ fix
  have oldZero (b : Z) (z : D.total) (hz : D.proj z ∈ skeleton X ((p:ℤ)-1)) :
      (v b).map z = E.sec (D.proj z) := by
    let w : part D (skeleton X p) := ⟨z,nested (by omega : (p:ℤ)-1 ≤ p) hz⟩
    exact (he b w).trans (congrArg Subtype.val ((s b).vanishes w hz))
  exact ⟨v,oldZero,hv,hb,
    fun b z hz => (he b.val ⟨z,hz⟩).trans (congrArg Subtype.val (zero b.val b.property _)),
    fun b => FibreStableCone.extMap fun z => Subtype.ext (he b z)⟩
end
end IndexGeometry.TOP08.CollapseComparison.Extension

namespace IndexGeometry.TOP08.CollapseComparison.Transport
open P202.Cellular CellPages.SectionIncidence ThomFamily FibreEvaluationSpec SectionModel
open Extension JointGeometry.Spectra.Specs ThomFamilies
open scoped unitInterval
universe u
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {W Y : TopCat.{u}} {P E : Sectioned Y} {ι d₁ d₂ : C(W,Y)}
  {H : ι.Homotopy d₁} {K : ι.Homotopy d₂} (T : Transport P E H K)

lemma filtered_zero {A : Set Y} (s : Maps P E)
    (h : ∀ z, s.map z = E.sec (P.proj z))
    (g : BasedMap (rebase ι P).reduced (restrict E A).reduced)
    (hg : (includePart E _).comp g = T.diagonalMap s) (z : (rebase ι P).reduced) :
    g z = (restrict E A).reduced.point := by
  apply includePart_injective E A
  change ((includePart E A).comp g) z = E.reduced.point
  rw [hg]
  induction z using sectionInd (rebase ι P) with
  | pt => rfl
  | mk z =>
    exact (congrArg E.collapse (T.endpointZero s z ((h _).trans
      (congrArg E.sec ((T.inputOver 1 z).trans (K.apply_one _)))))).trans (section_mk E _)

variable [CWStructure Y] [Finite (Σ j, Cell Y j)] {Z : BasedSpace.{u}}

/-- A lift of a layer family, together with its evaluated relative
disk and its boundary in the next reversed filtration stage. -/
structure Connecting (B : Set Z) (base : Z.point ∈ B) (n : ℤ) (p : ℕ)
    (s : Z → LayerSection P E p) where
  lift : Z → Maps P E
  continuous_lift : Continuous fun w : Z × P.total => (lift w.1).map w.2
  marked : ∀ z, (lift Z.point).map z = E.sec (P.proj z)
  oldZero : ∀ t z, P.proj z ∈ skeleton Y ((p:ℤ)-1) → (lift t).map z = E.sec (P.proj z)
  boundaryZero : ∀ t : B, ∀ z, P.proj z ∈ skeleton Y p → (lift t.val).map z = E.sec (P.proj z)
  agrees : ∀ t, strictRestriction (lift t) p (oldZero t) = s t
  diskEval : Z → BasedMap (rebase ι P).reduced (restrict E (skeleton Y (n-p))).reduced
  rimEval : B → BasedMap (rebase ι P).reduced (restrict E (skeleton Y (n-((p:ℤ)+1)))).reduced
  continuous_disk : Continuous fun w : Z × (rebase ι P).reduced => diskEval w.1 w.2
  continuous_rim : Continuous fun w : B × (rebase ι P).reduced => rimEval w.1 w.2
  disk_base : ∀ z, diskEval Z.point z = (restrict E (skeleton Y (n-p))).reduced.point
  rim_base : ∀ z, rimEval ⟨Z.point,base⟩ z =
    (restrict E (skeleton Y (n-((p:ℤ)+1)))).reduced.point
  quotient : ∀ t, T.LayerFormula n p (s t) ((project E n p).comp (diskEval t))
  boundary : ∀ t : B, ∀ z, (FilteredPairing.subspace E
    (nested (Y := Y) (show n-((p:ℤ)+1) ≤ n-p by omega))).map (rimEval t z) = diskEval t.val z
  disk_formula : ∀ t, (includePart E _).comp (diskEval t) = T.diagonalMap (lift t)
  rim_formula : ∀ t : B, (includePart E _).comp (rimEval t) = T.diagonalMap (lift t.val)

theorem connecting [LocallyCompactSpace Z] (m : Mobile P) (k : Mobile E)
    (B : Set Z) [LocallyCompactSpace B] (base : Z.point ∈ B)
    (n : ℤ) (p : ℕ) (h : productSkeleton d₁ d₂ n) (s : Z → LayerSection P E p)
    (hs : Continuous fun w : Z × (restrict P (skeleton Y p)).total => (s w.1).map w.2)
    (zero : ∀ b ∈ B, ∀ z, (s b).map z =
      (restrict E (skeleton Y p)).sec ((restrict P (skeleton Y p)).proj z))
    (c : C(I × Z,Z)) (c₀ : ∀ z, c (0,z) = Z.point) (c₁ : ∀ z, c (1,z) = z)
    (fix : ∀ t, c (t,Z.point) = Z.point) :
    Nonempty (T.Connecting B base n p s) := by
  obtain ⟨v,ho,hv,hb,hr,he⟩ := liftLayer m k p B base s hs zero c c₀ c₁ fix
  obtain ⟨g,b,cg,cb,q,r,fg,fb⟩ := T.relative_family B n p h v hv ho hr
  refine ⟨⟨v,hv,hb,ho,hr,he,g,b,cg,cb,T.filtered_zero _ hb _ (fg _),
    T.filtered_zero _ hb _ (fb ⟨Z.point,base⟩),?_,r,fg,fb⟩⟩
  intro t
  rw [← he t]
  exact q t
end IndexGeometry.TOP08.CollapseComparison.Transport

namespace IndexGeometry.TOP08.CollapseComparison.Transport
open P202.Cellular CellPages CellPages.SectionIncidence ThomFamily FibreEvaluationSpec SectionModel
open Extension JointGeometry.Spectra.Specs CellPages.DiskModel
open scoped unitInterval
universe u
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

abbrev markedDisk {d : ℕ} (a : rim.{u} d) : BasedSpace.{u} := based (disk.{u} d) a.val
set_option synthInstance.maxHeartbeats 150000

def contractDisk {d : ℕ} (a : rim.{u} d) : C(I × disk.{u} d,disk.{u} d) :=
  ⟨fun w => ULift.up ⟨(1-(w.1:ℝ)) • vec a.val + (w.1:ℝ) • vec w.2,
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) a.val.down.property w.2.down.property
      (sub_nonneg.mpr w.1.property.2) w.1.property.1 (sub_add_cancel _ _)⟩,
    continuous_uliftUp.comp ((((continuous_const.sub continuous_fst.subtype_val).smul
      continuous_const).add (continuous_fst.subtype_val.smul
      (continuous_uliftDown.comp continuous_snd).subtype_val)).subtype_mk _)⟩

variable {W Y : TopCat.{u}} {P E : Sectioned Y} {ι d₁ d₂ : C(W,Y)}
  {H : ι.Homotopy d₁} {K : ι.Homotopy d₂} (T : Transport P E H K)
  [CWStructure Y] [Finite (Σ j, Cell Y j)]

theorem connectingDisk (m : Mobile P) (k : Mobile E) {d : ℕ} (a : rim.{u} d)
    (n : ℤ) (p : ℕ) (h : productSkeleton d₁ d₂ n) (s : disk.{u} d → LayerSection P E p)
    (hs : Continuous fun w : disk.{u} d × (restrict P (skeleton Y p)).total => (s w.1).map w.2)
    (zero : ∀ b ∈ rim d, ∀ z, (s b).map z =
      (restrict E (skeleton Y p)).sec ((restrict P (skeleton Y p)).proj z)) :
    Nonempty (T.Connecting (Z := markedDisk a) (rim d) a.property n p s) := by
  letI : LocallyCompactSpace (markedDisk a) := inferInstanceAs (LocallyCompactSpace (disk.{u} d))
  letI : LocallyCompactSpace (rim.{u} d) := inferInstanceAs (LocallyCompactSpace (↥(rim.{u} d)))
  letI : LocallyCompactSpace (↥(show Set (markedDisk a) from rim d)) := inferInstanceAs (LocallyCompactSpace (↥(rim.{u} d)))
  refine T.connecting (Z := markedDisk a) m k (rim d) a.property n p h s hs zero
    (contractDisk a) ?_ ?_ ?_
  · intro z
    apply vec_inj
    change (1-((0:I):ℝ)) • vec a.val + ((0:I):ℝ) • vec z = vec a.val
    simp
  · intro z
    apply vec_inj
    change (1-((1:I):ℝ)) • vec a.val + ((1:I):ℝ) • vec z = vec z
    simp
  · intro t
    apply vec_inj
    change (1-(t:ℝ)) • vec a.val + (t:ℝ) • vec a.val = vec a.val
    rw [← add_smul,sub_add_cancel,one_smul]

end IndexGeometry.TOP08.CollapseComparison.Transport

namespace IndexGeometry.TOP08.CollapseComparison.Transport
open P202.Cellular CellPages.SectionIncidence ThomFamily FibreEvaluationSpec SectionModel
open Extension JointGeometry.Spectra.Specs ThomFamilies
open scoped unitInterval
universe u
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {W Y : TopCat.{u}} {P E : Sectioned Y} {ι d₁ d₂ : C(W,Y)}
  {H : ι.Homotopy d₁} {K : ι.Homotopy d₂} (T : Transport P E H K)
  [T2Space Y] [LocallyCompactSpace W]

local instance cylLC : LocallyCompactSpace (cylinder W) :=
  inferInstanceAs (LocallyCompactSpace (I × W))

def suspend : Transport P.suspend E.suspend H K where
  input := (Shape.susp P).motion T.input
  back := (Shape.susp E).motion T.back
  output := (Shape.susp E).motion T.output

def iterate : ∀ m, Transport (stage P m) (stage E m) H K
  | 0 => T
  | m+1 => (iterate m).suspend

def latInput (t : I) (z : (rebase ι P).total) : (rebase ι P.suspend).total :=
  ⟨(z.val.1,P.latitude (t,z.val.2)),z.property⟩

lemma in_lat (b t : I) (z : (rebase ι P).total) :
    T.suspend.inFamily (b,latInput t z) = P.latitude (t,T.inFamily (b,z)) :=
  (Shape.susp P).motionMap_mk T.input (b,z.val.1) (.inr (t,z.val.2)) z.property

lemma out_lat (t : I) (z : Graph (follow K) E.proj) :
    T.suspend.outFamily ⟨(z.val.1,E.latitude (t,z.val.2)),z.property⟩ =
      E.latitude (t,T.outFamily z) := by
  have e := (Shape.susp E).motionMap_mk T.back z.val.1 (.inr (t,z.val.2)) z.property
  apply Eq.trans _ ((Shape.susp E).motionMap_mk T.output z.val.1
    (.inr (t,T.back.move z)) (T.back.proj z).symm)
  apply congrArg T.suspend.output.move
  exact Subtype.ext (Prod.ext rfl e)

lemma moving_lat {s : Maps P E} {s' : Maps P.suspend E.suspend} (h : Raises s s')
    (b t : I) (z : (rebase ι P).total) :
    T.suspend.moving s' (b,latInput t z) = E.latitude (t,T.moving s (b,z)) := by
  let w : Graph (follow K) E.proj := ⟨((b,z.val.1),s.map (T.inFamily (b,z))),
    ((s.over _).trans (T.inputOver b z)).symm⟩
  apply Eq.trans _ (T.out_lat t w)
  apply congrArg T.suspend.outFamily
  exact Subtype.ext (Prod.ext rfl ((congrArg s'.map (T.in_lat b t z)).trans (h t _)))

open FibreEvaluation.ReductionMaps

def inputAt (ι : C(W,Y)) (P : Sectioned Y) (m : ℕ) :
    Maps (stage (rebase ι P) m) (rebase ι (stage P m)) where
  map := ⟨fun z => ⟨((stage (rebase ι P) m).proj z,((rebaseChange ι P).iterate m).down z),
    (((rebaseChange ι P).iterate m).proj z).symm⟩,
    ((stage (rebase ι P) m).proj.continuous.prodMk
      ((rebaseChange ι P).iterate m).down.continuous).subtype_mk _⟩
  «over» _ := rfl
  based w := Subtype.ext (Prod.ext ((stage (rebase ι P) m).law w)
    (((rebaseChange ι P).iterate m).sec w))
  vanishes _ h := h.elim

lemma inputAt_lat (m : ℕ) (t : I) (z : (stage (rebase ι P) m).total) :
    (inputAt ι P (m+1)).map ((stage (rebase ι P) m).latitude (t,z)) =
      latInput t ((inputAt ι P m).map z) := rfl

section Output
variable (E : Sectioned Y) (A : Set Y) [LocallyCompactSpace (TopCat.of A)]

def outputAt (m : ℕ) : Maps (restrict (stage E m) A) (stage (restrict E A) m) :=
  (restrictionChange (stage E m) A).forget.read ((restrictionChange E A).iterate m)
    ⟨ContinuousMap.id _,fun _ => rfl,fun _ => rfl,fun _ h => h.elim⟩

lemma outputAt_down (m : ℕ) (z : (restrict (stage E m) A).total) :
    ((restrictionChange E A).iterate m).down ((outputAt E A m).map z) = z.val :=
  ((restrictionChange E A).iterate m).down_up _

lemma outputAt_lat (m : ℕ) (t : I) (z : (restrict (stage E m) A).total) :
    (outputAt E A (m+1)).map ⟨(stage E m).latitude (t,z.val),z.property⟩ =
      (stage (restrict E A) m).latitude (t,(outputAt E A m).map z) := by
  apply ((restrictionChange E A).iterate (m+1)).inject
  · exact ((outputAt E A (m+1)).over _).trans ((outputAt E A m).over z).symm
  · rw [outputAt_down]
    exact congrArg (fun w => (stage E m).latitude (t,w)) (outputAt_down E A m z).symm

end Output

variable [CWStructure Y] [Finite (Σ j, Cell Y j)] {n p : ℤ}
  (h : productSkeleton d₁ d₂ n) [LocallyCompactSpace (TopCat.of (skeleton Y (n-p)))]

abbrev Strict (P E : Sectioned Y) (p : ℤ) (m : ℕ) :=
  MapRel (stage P m) (stage E m) (skeleton Y (p-1))

def raw (h : productSkeleton d₁ d₂ n) (m : ℕ) (s : Strict P E p m) :=
  ((T.iterate m).filtered n p h (absolute s) s.vanishes).choose

lemma raw_formula (m : ℕ) (s : Strict P E p m) (h : productSkeleton d₁ d₂ n) :
    (includePart (stage E m) _).comp (T.raw h m s) = (T.iterate m).diagonalMap (absolute s) :=
  ((T.iterate m).filtered n p h (absolute s) s.vanishes).choose_spec.1

def level (h : productSkeleton d₁ d₂ n) (m : ℕ) (s : Strict P E p m) :
    Maps (reducedStage (rebase ι P) m) (reducedStage (restrict E (skeleton Y (n-p))) m) := by
  let r := reduction (rebase ι P)
  let a := reduction (restrict E (skeleton Y (n-p)))
  let g := (FibreEvaluation.induced (outputAt E (skeleton Y (n-p)) m)).comp
    ((T.raw h m s).comp (FibreEvaluation.induced (inputAt ι P m)))
  refine ⟨⟨fun z => a.e m (g ((r.e m).symm z)), (a.e m).continuous.comp (g.hom.continuous.comp (r.e m).symm.continuous)⟩,
    fun _ => rfl,?_,fun _ e => e.elim⟩
  intro x
  change a.e m (g ((r.e m).symm ((reducedStage (rebase ι P) m).sec .unit))) = _
  rw [← r.based,Homeomorph.symm_apply_apply,BasedMap.point_eq,a.based]

lemma level_apply (h : productSkeleton d₁ d₂ n) (m : ℕ) (s : Strict P E p m)
    (z : (stage (rebase ι P) m).total) :
    (T.level h m s).map ((reduction (rebase ι P)).e m ((stage (rebase ι P) m).collapse z)) =
      (reduction (restrict E (skeleton Y (n-p)))).e m
        (FibreEvaluation.induced (outputAt E (skeleton Y (n-p)) m)
          (T.raw h m s ((rebase ι (stage P m)).collapse ((inputAt ι P m).map z)))) := by
  let r := reduction (rebase ι P)
  let a := reduction (restrict E (skeleton Y (n-p)))
  let g := (FibreEvaluation.induced (outputAt E (skeleton Y (n-p)) m)).comp
    ((T.raw h m s).comp (FibreEvaluation.induced (inputAt ι P m)))
  exact congrArg (fun x => a.e m (g x)) ((r.e m).symm_apply_apply _)

lemma level_old (h : productSkeleton d₁ d₂ n) (m : ℕ) (s : Strict P E p m)
    (z : (stage (rebase ι P) m).total)
    (hz : d₂ ((stage (rebase ι P) m).proj z) ∈ skeleton Y (p-1)) :
    (T.level h m s).map ((reduction (rebase ι P)).e m ((stage (rebase ι P) m).collapse z)) =
      (reducedStage (restrict E (skeleton Y (n-p))) m).sec .unit := by
  have e := ((T.iterate m).filtered n p h (absolute s) s.vanishes).choose_spec.2.1
    ((inputAt ι P m).map z) hz
  rw [T.level_apply]
  unfold raw
  rw [e,BasedMap.point_eq,Reduction.based]

lemma level_new (h : productSkeleton d₁ d₂ n) (m : ℕ) (s : Strict P E p m)
    (z : (stage (rebase ι P) m).total)
    (hz : d₁ ((stage (rebase ι P) m).proj z) ∈ skeleton Y (n-p)) :
    (T.level h m s).map ((reduction (rebase ι P)).e m ((stage (rebase ι P) m).collapse z)) =
      (reduction (restrict E (skeleton Y (n-p)))).e m
        ((stage (restrict E (skeleton Y (n-p))) m).collapse
          ((outputAt E (skeleton Y (n-p)) m).map
            ⟨(T.iterate m).endpoint (absolute s) ((inputAt ι P m).map z),
            ((T.iterate m).endpointOver (absolute s) ((inputAt ι P m).map z)).symm ▸ hz⟩)) := by
  have e := ((T.iterate m).filtered n p h (absolute s) s.vanishes).choose_spec.2.2
    ((inputAt ι P m).map z) hz
  rw [T.level_apply]
  unfold raw
  rw [e]
  rfl

open FibreEvaluation Pinch
open FilteredPairing (R)

lemma covers (h : productSkeleton d₁ d₂ n) (w : W) :
    d₂ w ∈ skeleton Y (p-1) ∨ d₁ w ∈ skeleton Y (n-p) := by
  obtain ⟨i,j,e,a,b⟩ := h w
  by_cases hj : j ≤ p-1
  · exact .inl (nested hj b)
  exact .inr (nested (by omega) a)

lemma level_lat (h : productSkeleton d₁ d₂ n) (m : ℕ)
    (s : Strict P E p (m+1)) (t : I) (z : (stage (rebase ι P) m).total) :
    (T.level h (m+1) s).map ((reducedStage (rebase ι P) m).latitude
      (t,(reduction (rebase ι P)).e m ((stage (rebase ι P) m).collapse z))) =
    (T.level h (m+1) s).map ((reduction (rebase ι P)).e (m+1)
      ((stage (rebase ι P) (m+1)).collapse ((stage (rebase ι P) m).latitude (t,z)))) :=
  congrArg (T.level h (m+1) s).map ((reduction (rebase ι P)).lat m t z).symm

lemma level_raise (h : productSkeleton d₁ d₂ n) (m : ℕ)
    {s : Strict P E p m} {s' : Strict P E p (m+1)} (e : Raises s s') :
    Raises (T.level h m s) (T.level h (m+1) s') := by
  intro t w
  induction w using reduced_ind (reduction (rebase ι P)) m with
  | base =>
    change (T.level h (m+1) s').map ((reducedStage (rebase ι P) m).latitude
      (t,(reducedStage (rebase ι P) m).sec .unit)) = _
    rw [FibreStableCone.axis,(T.level h m s).based,FibreStableCone.axis]
    exact (T.level h (m+1) s').based _
  | mk z =>
    let v := (stage (rebase ι P) m).latitude (t,z)
    refine (T.level_lat h m s' t z).trans ?_
    rcases covers (p := p) h ((stage (rebase ι P) m).proj z) with a|a
    · refine (T.level_old h (m+1) s' v a).trans ?_
      rw [T.level_old h m s z a,FibreStableCone.axis]
      rfl
    · refine (T.level_new h (m+1) s' v a).trans ?_
      rw [T.level_new h m s z a,← Reduction.lat]
      apply congrArg
      apply congrArg
      refine Eq.trans ?_ (outputAt_lat E _ m t _)
      apply congrArg
      apply Subtype.ext
      exact (T.iterate m).moving_lat (s := absolute s) (s' := absolute s') e 1 t
        ((inputAt ι P m).map z)

private lemma continuousSandwich {A B C D Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] [TopologicalSpace Z]
    (f : C(A,B)) (g : C(C,D)) (k : Z → B → C)
    (hk : Continuous fun w : Z × B => k w.1 w.2) :
    Continuous fun w : Z × A => g (k w.1 (f w.2)) :=
  g.continuous.comp (hk.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd)))

lemma level_continuous {Z : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z]
    (h : productSkeleton d₁ d₂ n) (m : ℕ) (s : Z → Strict P E p m)
    (hs : Continuous fun w : Z × (stage P m).total => (s w.1).map w.2) :
    Continuous fun w : Z × (reducedStage (rebase ι P) m).total =>
      (T.level h m (s w.1)).map w.2 := by
  let f := (induced (inputAt ι P m)).hom.comp
    ⟨_, ((reduction (rebase ι P)).e m).symm.continuous⟩
  let g := (ContinuousMap.mk _ ((reduction (restrict E (skeleton Y (n-p)))).e m).continuous).comp
    (induced (outputAt E (skeleton Y (n-p)) m)).hom
  exact continuousSandwich f g (fun i => (T.raw h m (s i)).hom)
    ((T.iterate m).filtered_continuous n p h (fun i => absolute (s i)) hs
      (fun i => (s i).vanishes) (fun i => T.raw h m (s i)) (fun i => T.raw_formula m _ h))

lemma level_track (h : productSkeleton d₁ d₂ n) (m : ℕ)
    {s s' : Strict P E p m} (e : Track s s') :
    Track (T.level h m s) (T.level h m s') := by
  obtain ⟨G,rfl,rfl,c⟩ := asFamily e
  exact familyTrack (fun t => T.level h m (G t)) (T.level_continuous h m G c)

lemma level_congr_lat (h : productSkeleton d₁ d₂ n) (m : ℕ)
    (s s' : Strict P E p (m+1)) (t t' : I)
    (e : ∀ z, s.map ((stage P m).latitude (t,z)) = s'.map ((stage P m).latitude (t',z)))
    (z : (stage (rebase ι P) m).total) :
    (T.level h (m+1) s).map ((reducedStage (rebase ι P) m).latitude
      (t,(reduction (rebase ι P)).e m ((stage (rebase ι P) m).collapse z))) =
    (T.level h (m+1) s').map ((reducedStage (rebase ι P) m).latitude
      (t',(reduction (rebase ι P)).e m ((stage (rebase ι P) m).collapse z))) := by
  let v := fun b : I => (stage (rebase ι P) m).latitude (b,z)
  refine (T.level_lat h m s t z).trans (Eq.trans ?_ (T.level_lat h m s' t' z).symm)
  rcases covers (p := p) h ((stage (rebase ι P) m).proj z) with a|a
  · exact (T.level_old h (m+1) s (v t) a).trans (T.level_old h (m+1) s' (v t') a).symm
  refine (T.level_new h (m+1) s (v t) a).trans
    (Eq.trans ?_ (T.level_new h (m+1) s' (v t') a).symm)
  apply congrArg
  apply congrArg
  apply congrArg
  apply Subtype.ext
  apply congrArg (T.iterate (m+1)).outFamily
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  let w := (inputAt ι P m).map z
  exact (congrArg s.map ((T.iterate m).in_lat 1 t w)).trans
    ((e _).trans (congrArg s'.map ((T.iterate m).in_lat 1 t' w)).symm)

lemma level_join (h : productSkeleton d₁ d₂ n) (m : ℕ)
    (s s' : Strict P E p (m+1)) :
    T.level h (m+1) (Pinch.join s s') =
      Pinch.join (T.level h (m+1) s) (T.level h (m+1) s') := by
  apply FibreStableCone.extLat
  intro t w
  induction w using reduced_ind (reduction (rebase ι P)) m with
  | base =>
    rw [FibreStableCone.axis]
    exact ((T.level h (m+1) (Pinch.join s s')).based _).trans
      ((Pinch.join (T.level h (m+1) s) (T.level h (m+1) s')).based _).symm
  | mk z =>
    erw [join_lat]
    split
    · exact T.level_congr_lat h m _ s t _ (fun x => (join_lat s s' t x).trans (if_pos ‹_›)) z
    · exact T.level_congr_lat h m _ s' t _ (fun x => (join_lat s s' t x).trans (if_neg ‹_›)) z

attribute [local instance] Pinch.stableGroup

def stableFn (h : productSkeleton d₁ d₂ n) :
    Stable P E (skeleton Y (p-1)) →
      Stable (R (rebase ι P)) (R (restrict E (skeleton Y (n-p)))) ∅ :=
  Quot.lift (fun v : Rep P E (skeleton Y (p-1)) =>
    cls (D := R (rebase ι P)) (E := R (restrict E (skeleton Y (n-p)))) v.1
      (T.level h v.1 v.2)) (by
    intro _ _ e
    cases e with
    | track a => exact Quot.sound (.track (T.level_track h _ a))
    | raise a => exact Quot.sound (.raise (T.level_raise h _ a)))

lemma stableFn_add (h : productSkeleton d₁ d₂ n) (x y : Stable P E (skeleton Y (p-1))) :
    T.stableFn (p := p) h (x+y) = T.stableFn (p := p) h x + T.stableFn (p := p) h y := by
  obtain ⟨m,f,g,rfl,rfl⟩ := Towers.pair_late x y
  let A := R (rebase ι P)
  let B := R (restrict E (skeleton Y (n-p)))
  change T.stableFn (p := p) h ((stableGroup P E (skeleton Y (p-1))).add _ _) =
    (stableGroup A B ∅).add (cls (D := A) (E := B) (m+2) (T.level h (m+2) f))
      (cls (D := A) (E := B) (m+2) (T.level h (m+2) g))
  rw [sum_formula,sum_formula]
  exact congrArg (cls (D := A) (E := B) (m+2)) (T.level_join h (m+1) f g)

def strictEvaluation (h : productSkeleton d₁ d₂ n) :
    Stable P E (skeleton Y (p-1)) →+
      Stable (R (rebase ι P)) (R (restrict E (skeleton Y (n-p)))) ∅ where
  toFun := T.stableFn (p := p) h
  map_add' := T.stableFn_add (p := p) h
  map_zero' := by
    have e := T.stableFn_add (p := p) h 0 0
    rw [zero_add] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)

end IndexGeometry.TOP08.CollapseComparison.Transport

namespace IndexGeometry.TOP08.CollapseComparison
open P202.Cellular CellPages CellPages.SectionIncidence ThomFamily FibreEvaluationSpec SectionModel
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

def present {D : Diagram.{u}} {C : TOP05.Couples.Couple.{u}}
    {A : TOP05.Couples.Target C} (h : D.Presents C A) : Presentation D C A :=
  Classical.choice (show Nonempty (Presentation D C A) by
    obtain ⟨d,e,t,u,v,w,x⟩ := h
    exact ⟨⟨d,e,t,u,v,w,x⟩⟩)

namespace Transport
variable {W Y : TopCat.{u}} {P E : Sectioned Y} {ι d₁ d₂ : C(W,Y)}
  {H : ι.Homotopy d₁} {K : ι.Homotopy d₂} (T : Transport P E H K)

def travel : Travel H K P E where
  forward := T.inFamily
  along := T.inputOver
  axis := T.inputSec
  start z := T.input.fixed ⟨((0,z.val.1),z.val.2),z.property⟩ rfl
  back := T.back.move
  overBack := T.back.proj
  axisBack z h :=
    (congrArg T.back.move (show z = ⟨(z.val.1,E.sec (follow K z.val.1)),(E.law _).symm⟩ from
      Subtype.ext (Prod.ext rfl h))).trans (T.back.sec z.val.1)
  startBack z h := T.back.fixed z h
  out := ⟨fun z => T.output.move ⟨((z.1,z.2.val.1),z.2.val.2),z.2.property⟩,
    T.output.move.continuous.comp (((continuous_fst.prodMk continuous_snd.subtype_val.fst).prodMk
      continuous_snd.subtype_val.snd).subtype_mk _)⟩
  overOut t z := T.output.proj ⟨((t,z.val.1),z.val.2),z.property⟩
  axisOut t x := T.output.sec (t,x)
  startOut z := T.output.fixed ⟨((0,z.val.1),z.val.2),z.property⟩ rfl

variable [T2Space Y] [LocallyCompactSpace W]

def bi (a b : ℕ) : Transport (stage P a) (stage E b) H K where
  input := (T.iterate a).input
  back := (T.iterate b).back
  output := (T.iterate b).output

def travels : Travels H K P E where
  run a b := (T.bi a b).travel
  input a b t s z := (T.iterate a).in_lat t s z
  back a b s z := (Shape.susp (stage E b)).motionMap_mk (T.iterate b).back
    z.val.1 (.inr (s,z.val.2)) z.property
  output a b t s z := (Shape.susp (stage E b)).motionMap_mk (T.iterate b).output
    (t,z.val.1) (.inr (s,z.val.2)) z.property
  sameIn _ _ := rfl
  sameBack _ _ := rfl
  sameOut _ _ := rfl

variable [CWStructure Y] [Finite (Σ j, Cell Y j)]

theorem formula (n r : ℤ) (h : productSkeleton d₁ d₂ n)
    (a b : ℕ) (s : PartialMap (stage P a) (stage E b) r) :
    ∃ g, (T.travels.run a b).formula n r s g := by
  let U := T.bi a b
  obtain ⟨g,zero,rep⟩ := U.layer n r h s
  refine ⟨g,zero,?_⟩
  intro z
  let v : (restrict (stage P a) (skeleton Y r)).total :=
    ⟨U.inFamily (1,z.val),by rw [inputOver,K.apply_one]; exact z.property.2⟩
  let y : Graph (follow K) (stage E b).proj := ⟨((1,z.val.val.1),(s.map v).val),
    (U.valueOver r s z.val z.property.2).symm⟩
  exact ⟨v,y,⟨(z.val.val.1,U.back.move y),(U.back.proj y).symm⟩,
    ⟨U.localOutput r s z.val z.property.2,(U.localOver r s z.val z.property.2).symm ▸ z.property.1⟩,
    rfl,rfl,rfl,rfl,rep z⟩
end Transport

section Disks
open CellPages.ThomIncidence CellPages.ThomIncidence.Skeleton
open CellPages.ThomIncidence.DiskCollar FibreThomTower
variable {X V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
  (q : C(V,X)) (l : ℕ) (T : ThomTower O L q l)
  (A : Presentation (diagram O L q l) T.couple T.target)

/- The inverse disk splitting on a single summand is postcomposition
by the suspended characteristic square, on both halves of the cone. -/
include P in
theorem diskConversion (hq : Fibration q) (b : ℤ) (d : ℕ) :
    ∃ (u : ∀ c, DiskInsertion q l O b d c)
      (e : chIndex T.couple b d ≃+ (∀ c, diskCh O q l b d c)),
    ∀ c z, A.e (-↑d) (-↑d-b) (e.symm (Pi.single c z)) =
      FibreStableCone.post O (src (pos l (-↑d-b))) (u c).send z := by
  letI : Finite (CellAt X d) := Skeleton.finite d
  letI : Fintype (CellAt X d) := Fintype.ofFinite _
  let m := neg l (-↑d-b)
  obtain ⟨K,f,g,C⟩ := (attachment q d).stages O (fun i =>
    (existsCollar _ (ThomLocalComparison.pullFib hq (chart d i))).some) m
  obtain ⟨e,_,he⟩ := K.splitAt O P L (src (pos l (-↑d-b))) (fun i => (C i).some)
  let u : ∀ c, DiskInsertion q l O b d c := fun c => {
    cell := fresh q c
    cellBase := fun _ => rfl
    cellTotal := fun _ => rfl
    face := Skeleton.face q c
    faceBase := fun _ => rfl
    faceTotal := fun _ => rfl
    send := K.diskMap c
    base := by
      intro z
      change (FibreCone.incl _).map ((K.cell c).map z) = _
      rw [g]
      rfl
    side := by
      intro t z
      change FibreCone.cyl (O.liftMap (advance q (-↑d)) m) (t,(K.face c).map z) = _
      rw [f]
      rfl }
  refine ⟨u,(A.e (-(d : ℤ)) (-(d : ℤ)-b)).trans e,fun c z => ?_⟩
  exact ((A.e (-(d : ℤ)) (-(d : ℤ)-b)).apply_symm_apply _).trans (he c z)

open FilteredPairing.Transport in
omit [Finite (Σ j, Cell X j)] in
theorem shiftRoute (h : FibreStableCone.StableConeLaws O L) (k n : ℕ) (r i : ℤ) :
    ∃ e : FilteredPairing.Transport.Change O (arr q n r) (pos l (i-n)) (neg l (i-n))
      (n+k+l+(-i).toNat) (k+i.toNat), Route O L _ _ _ e := by
  apply FibreFilteredPairing.Descent.reach O L h
  · unfold neg; omega
  · unfold pos neg; omega

end Disks
end IndexGeometry.TOP08.CollapseComparison

namespace IndexGeometry.TOP08.CollapseComparison
open P202.Cellular CellPages CellPages.SectionIncidence ThomFamily FibreEvaluationSpec SectionModel
open SectionDegree Relative
universe u
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

section SectionCoordinates
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {O : Operations.{u}} {P : Precomposition O} {L : Cancellation O}
  {p : C(U,X)} {q : C(V,X)} {k l : ℕ}
  (S : SectionTower O P L p q k l unitParam)
  (A : Presentation (sectionDiagram O P L (source p l unitParam) (target q k)) S.C S.T)
  (s : Comparisons O P L (source p l unitParam) (target q k))

def rowAt (r i : ℤ) := (A.e r i).trans (s r i).iso.symm

omit [Finite (Σ j, Cell X j)] in
lemma rowAt_face (r i c j : ℤ) (e : r+1=c) (h : i+1=j) (x : S.C.E r i) :
    rowAt S A s c j (dOne S.C r i c j e h x) =
      localD s r i c j e h (rowAt S A s r i x) := by
  subst c j
  let a := s r i
  let b := s (r+1) (i+1)
  apply b.iso.symm_apply_eq.mpr
  refine (A.quo (r+1) (i+1) (TOP05.Couples.k S.C r i x)).trans ?_
  rw [A.bd]
  exact (congrArg (fun y => toLayer O P L (target q k) (change (source p l unitParam)
    (stepIncl (r+1))) (i+1) (connecting O P (target q k)
      (change (source p l unitParam) (stepIncl r)) i y))
      (a.iso.apply_symm_apply (A.e r i x)).symm).trans
        (iso_facePull a b (a.iso.symm (A.e r i x))).symm

/-- Reuse the chart restrictions while retaining the chosen tower
presentation throughout the differential and the disk product. -/
def sectionDisks (hp : Fibration p) (hq : Fibration q) (b : ℤ) : ProductData S b :=
  let R := (geometricProduct hp hq S b).some
  let e := fun n : ℕ => rowAt S A s n (n-b)
  { R with
    comparisons := s
    row := e
    face_eq := fun n x => rowAt_face S A s n (n-b) (↑(n+1 : ℕ)) (↑(n+1 : ℕ)-b)
      (by omega) (by omega) x
    product := fun n => (e n).trans ((R.changeTarget n).trans
      ((R.raw n).trans (AddEquiv.piCongrRight (R.rawDisk n))))
    restriction := fun _ _ _ => rfl }

end SectionCoordinates
end IndexGeometry.TOP08.CollapseComparison

namespace IndexGeometry.TOP08.CollapseComparison.Support
open P202.Cellular CellPages CellPages.SectionIncidence ThomFamily FibreEvaluationSpec SectionModel
open FibreEvaluation
open Towers (ops)
open FibreStableCone (post comp post_comp post_cls extMap post_ident)
open FilteredPairing (R reduce)
open FibreSectionModel.Layer (lat_ind lat)
open ThomFamilies ThomFamilies.FibreModel CollapseDualitySpec
open ReductionMaps (reduction)
open scoped unitInterval
universe u
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pinch.stableGroup

variable {X Y U : TopCat.{u}} {f : C(Y,X)} {D : Sectioned Y} {E : Sectioned X}

def pushBase (a : OverMap f D E) : Maps (R D) (R E) :=
  ptMap (descend D (E.collapse.comp a.val) (fun x =>
    (congrArg E.collapse (a.sec x)).trans (section_mk E _)))

lemma pushBase_lat (a : OverMap f D E) (m : ℕ) (z : (stage D m).total) :
    (ops.liftMap (pushBase a) m).map ((reduction D).e m ((stage D m).collapse z)) =
      (reduction E).e m ((stage E m).collapse ((a.iterate m).val z)) := by
  induction m with
  | zero => rw [ops.start,Reduction.zero,Reduction.zero]; rfl
  | succ m ih =>
    revert z
    apply lat_ind
    · intro x
      erw [section_mk,Reduction.based,MapRel.based,OverMap.sec,section_mk,Reduction.based]
    · intro t z
      unfold lat
      erw [Reduction.lat,ops.step (pushBase a) m,ih]
      exact ((reduction E).lat m t ((a.iterate m).val z)).symm

lemma pushBase_stage (a : OverMap f D E) (m : ℕ) :
    comp (ThomMap.enter E m) (ops.liftMap (pushBase a) m) =
      comp (pushBase (a.iterate m)) (ThomMap.enter D m) := by
  apply FibreFilteredPairing.reducedExt (reduction D) m
  intro z
  change ((reduction E).e m).symm
    ((ops.liftMap (pushBase a) m).map ((reduction D).e m ((stage D m).collapse z))) =
      (pushBase (a.iterate m)).map (((reduction D).e m).symm
        ((reduction D).e m ((stage D m).collapse z)))
  rw [pushBase_lat,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  rfl

lemma raise_onto {A B : Sectioned pt.{u}} (v : Maps A B) (d : ℕ)
    (h : Function.Surjective (post ops (sphere d) v)) (m : ℕ) :
    Function.Surjective (post ops (sphere (d+m)) (ops.liftMap v m)) := by
  induction m with
  | zero => rw [ops.start]; exact h
  | succ m ih =>
    intro y
    obtain ⟨x,hx⟩ := ih (Shift.cancel.drop (sphere (d+m)) (stage B m) ∅ y)
    refine ⟨(Shift.cancel.drop (sphere (d+m)) (stage A m) ∅).symm x,?_⟩
    apply (Shift.cancel.drop (sphere (d+m)) (stage B m) ∅).injective
    rw [FibreStableCone.step_eq ops v m,← FibreStableCone.one_eq ops]
    refine (coneLaws.natural _ _ _).trans ?_
    rw [AddEquiv.apply_symm_apply]
    exact hx

variable (p : C(U,X)) (f : C(Y,X))

def down : OverMap f (fibreCone (cp p f)) (fibreCone p) :=
  ⟨coneDown p f,coneDown_proj p f,fun _ => rfl⟩

lemma push_cone :
    comp (pushBase (down p f)) (ptMap (coneIn (cp p f))) =
      comp (ptMap (coneIn p)) (ptMap (ThomFamily.comparison p f).map) := by
  apply extMap
  intro z
  induction z using TOP05.Cofiber.coneInd (plusMap (cp p f)) with
  | l x => cases x <;> rfl
  | r t x => cases x <;> rfl

def addUnit (m : ℕ) : Maps (stage (fibreCone (cp p f)) m)
    (rebase f (source p m unitParam)) :=
  ((down p f).iterate m).read (rebaseChange f (source p m unitParam))
    (ops.liftMap (FibreFilteredPairing.insertParameter (fibreCone p) unitParam (.inl .unit)) m)

def remove (m : ℕ) : Maps (R (rebase f (source p m unitParam))) (R (bare p m)) :=
  comp (reduce (ops.liftMap (Column.forgetUnit (fibreCone p)) m))
    (pushBase (rebaseChange f (source p m unitParam)).forget)

lemma remove_add (m : ℕ) :
    comp (remove p f m) (reduce (addUnit p f m)) = pushBase ((down p f).iterate m) := by
  let D := fibreCone p
  let g := FibreFilteredPairing.insertParameter D unitParam (.inl .unit)
  let j := Column.forgetUnit D
  have e : comp (ops.liftMap j m) (ops.liftMap g m) = ident (stage D m) := by
    refine (Towers.lift_comp g j m).symm.trans ?_
    change ops.liftMap (comp j g) m = _
    rw [show comp j g = ident D from extMap (fun _ => rfl)]
    exact Towers.lift_id _ _
  apply extMap
  intro z
  induction z using sectionInd (stage (fibreCone (cp p f)) m) with
  | pt => rfl
  | mk z =>
    exact congrArg (stage D m).collapse
      (congrArg (fun v : Maps (stage D m) (stage D m) => v.map (((down p f).iterate m).val z)) e)

variable [CWStructure X] [Finite (Σ j, Cell X j)] [Nonempty X] (k l n : ℕ)
theorem ontoThom (hp : Spherical p k) (op : Orientation p k) :
    Function.Surjective (post ops (sphere (n+k)) (ptMap (thomIn p (skeleton X n)))) := by
  have a := allOnSkeleton n p k hp op
  have b : Function.Surjective (post ops (stage (atPt (TOP05.Spaces.plus pt.{u})) ((n : ℤ)+k).toNat)
    (ops.liftMap (ptMap (thomIn p (skeleton X n))) (-((n : ℤ)+k)).toNat)) := a
  rw [show ((n : ℤ)+k).toNat = n+k by omega,
    show (-((n : ℤ)+k)).toNat = 0 by omega,ops.start] at b
  exact b

theorem ontoBase (hp : Spherical p k) (op : Orientation p k) :
    Function.Surjective (post ops (sphere (n+k)) (pushBase (down p (inclusion X n)))) := by
  intro y
  obtain ⟨x,e⟩ := ontoThom p k n hp op (post ops (sphere (n+k)) (ptMap (coneOut p)) y)
  refine ⟨post ops (sphere (n+k)) (ptMap (coneIn (cp p (inclusion X n)))) x,?_⟩
  rw [post_comp,push_cone,← post_comp]
  change post ops _ (ptMap (coneIn p)) (post ops _ (ptMap (thomIn p (skeleton X n))) x) = _
  rw [e,post_comp,show comp (ptMap (coneIn p)) (ptMap (coneOut p)) = ident (R (fibreCone p))
    from extMap (coneEquiv p).symm_apply_apply,post_ident]

theorem ontoRemove (hp : Spherical p k) (op : Orientation p k) :
    Function.Surjective (post ops (sphere (n+k+l)) (remove p (inclusion X n) l)) := by
  intro y
  let A := sphere (n+k+l)
  let B := fibreCone p
  let j := inclusion X n
  obtain ⟨x,hx⟩ := raise_onto _ _ (ontoBase p k n hp op) l (post ops A (ThomMap.leave B l) y)
  refine ⟨post ops A (reduce (addUnit p j l))
    (post ops A (ThomMap.enter (fibreCone (cp p j)) l) x),?_⟩
  rw [post_comp,remove_add,post_comp,← pushBase_stage,← post_comp,hx,post_comp]
  rw [show comp (ThomMap.enter B l) (ThomMap.leave B l) = ident (R (stage B l))
    from extMap ((reduction B).e l).symm_apply_apply,post_ident]

theorem lift (hp : Spherical p k) (op : Orientation p k) (a : classes (bare p l) (n+k+l)) :
    Nonempty (Lift p k l n ops a) := by
  let j := inclusion X n
  let D := rebase j (source p l unitParam)
  let E := bare p l
  obtain ⟨b,hb⟩ := ontoRemove p k l n hp op a
  refine ⟨⟨Column.forgetUnit (fibreCone p),fun _ => rfl,b,reduction D,reduction E,?_⟩⟩
  intro m v hv
  refine ⟨ops.liftMap (remove p j l) m,?_,?_⟩
  · intro z
    unfold remove
    rw [FibreThomTower.lift_comp]
    exact (congrArg (ops.liftMap (reduce (ops.liftMap (Column.forgetUnit (fibreCone p)) l)) m).map
      (pushBase_lat (rebaseChange j (source p l unitParam)).forget m z)).trans
        (FibreFilteredPairing.lift_reduce ops _ (reduction _) (reduction E) _ _)
  · exact hb.symm.trans ((congrArg (post ops _ (remove p j l)) hv).trans (post_cls ops _ _ _))

end IndexGeometry.TOP08.CollapseComparison.Support

namespace IndexGeometry.TOP08.CollapseComparison.LayerSuspension
open P202.Cellular ThomFamily FibreEvaluationSpec SectionModel
open FibreSectionModel.Layer (lat lat_ind)
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X : TopCat.{u}} [CWStructure X] (E : Sectioned X) (n r : ℤ)

lemma kill (z : upper E n r) (h : killed E n r z) :
    insertLayer E n r z = (layerSpace E n r).point := Quot.sound (.zero z h)

def liftLat (t : I) (z : upper E n r) : upper E.suspend n r :=
  ⟨E.latitude (t,z.val),z.property⟩

def pathsOn : C(layerSpace E n r,C(I,layerSpace E.suspend n r)) := by
  let F : C(upper E n r × I,layerSpace E.suspend n r) :=
    (insertLayer E.suspend n r).comp
      ⟨fun z => liftLat E n r z.2 z.1,
        (E.latitude.continuous.comp (continuous_snd.prodMk continuous_fst.subtype_val)).subtype_mk _⟩
  let G : C(PUnit.{u+1},C(I,layerSpace E.suspend n r)) :=
    .const _ (.const _ (layerSpace E.suspend n r).point)
  refine ⟨Quot.lift (Sum.elim F.curry G) ?_,continuous_quot_lift _
    (F.curry.continuous.sumElim G.continuous)⟩
  intro _ _ h
  cases h with
  | zero z hz =>
    apply ContinuousMap.ext
    intro t
    apply kill E.suspend n r (liftLat E n r t z)
    rcases hz with a|⟨x,hx⟩
    · exact .inl a
    · exact .inr ⟨x,(congrArg (fun v => E.latitude (t,v)) hx).trans (FibreStableCone.axis E t x)⟩

lemma ends (t : I) (ht : t = 0 ∨ t = 1) (z : layerSpace E n r) :
    pathsOn E n r z t = (layerSpace E.suspend n r).point := by
  induction z using Quot.ind with
  | _ z =>
    rcases z with z|z
    · apply kill E.suspend n r (liftLat E n r t z)
      right
      refine ⟨E.proj z.val,?_⟩
      rcases ht with rfl|rfl
      · exact Quot.sound (.left z.val)
      · exact Quot.sound (.right z.val)
    · rfl

variable {B : Sectioned pt.{u}} (e : layerSpace E n r ≃ₜ B.total)
    (e₀ : e (layerSpace E n r).point = B.sec .unit)

def backwardMap (e₀ : e (layerSpace E n r).point = B.sec .unit) :
    C(B.suspend.total,layerSpace E.suspend n r) := by
  let f : C(I × B.total,layerSpace E.suspend n r) :=
    (pathsOn E n r).uncurry.comp
      ⟨fun z => (e.symm z.2,z.1),(e.symm.continuous.comp continuous_snd).prodMk continuous_fst⟩
  refine ⟨Quot.lift (Sum.elim (fun _ => (layerSpace E.suspend n r).point) f) ?_,
    continuous_quot_lift _ (continuous_const.sumElim f.continuous)⟩
  intro _ _ h
  cases h with
  | left z => exact ends E n r 0 (.inl rfl) _
  | right z => exact ends E n r 1 (.inr rfl) _
  | axis t x =>
    change pathsOn E n r (e.symm (B.sec .unit)) t = _
    rw [← e₀,Homeomorph.symm_apply_apply]
    rfl

variable [Finite (Σ j, Cell X j)]
include e₀ in
lemma nextLevel :
    ∃ a : layerSpace E.suspend n r ≃ₜ B.suspend.total,
      a (layerSpace E.suspend n r).point = B.suspend.sec .unit ∧
      ∀ t z, a (insertLayer _ n r (liftLat E n r t z)) =
        B.latitude (t,e (insertLayer E n r z)) := by
  let A := skeleton X (n-r)
  let f : E.total → B.total := fun z =>
    if h : E.proj z ∈ A then e (insertLayer E n r ⟨z,h⟩) else B.sec .unit
  have fe (z : upper E n r) : f z.val = e (insertLayer E n r z) := dite_eq_left z.property
  have ax (x : X) : f (E.sec x) = B.sec .unit := by
    unfold f
    split
    next h => exact (congrArg e (kill E n r ⟨E.sec x,h⟩ (.inr ⟨x,rfl⟩))).trans e₀
    · rfl
  have cf : ContinuousOn f (E.proj ⁻¹' A) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((e.continuous.comp (insertLayer E n r).continuous).congr fun z => (fe z).symm)
  let g := FibreFilteredPairing.Closed.step (D := E) (Y := B) f ax
  have cg : ContinuousOn g (E.suspend.proj ⁻¹' A) :=
    FibreFilteredPairing.Closed.step_cont (D := E) (Y := B) f ax A
      (FibreFilteredPairing.closedSkeleton X _) cf
  have ge (t : I) (z : upper E n r) : g (E.latitude (t,z.val)) =
      B.latitude (t,e (insertLayer E n r z)) := congrArg (lat B t) (fe z)
  have gz (z : upper E.suspend n r) (hz : killed E.suspend n r z) :
      g z.val = B.suspend.sec .unit := by
    rcases hz with hz|⟨x,hx⟩
    · obtain ⟨z,hz'⟩ := z
      induction z using Quot.ind with
      | _ z =>
        rcases z with x|⟨t,z⟩
        · rfl
        · exact (ge t ⟨z,hz'⟩).trans ((congrArg (lat B t)
            ((congrArg e (kill E n r ⟨z,hz'⟩ (.inl hz))).trans e₀)).trans
              (FibreStableCone.axis B t .unit))
    · rw [hx]; rfl
  let a : C(layerSpace E.suspend n r,B.suspend.total) :=
    ⟨Quot.lift (Sum.elim (fun z => g z.val) (fun _ => B.suspend.sec .unit))
      (by intro _ _ h; cases h with | zero z h => exact gz z h),
      continuous_quot_lift _ ((continuousOn_iff_continuous_domRestrict.mp cg).sumElim continuous_const)⟩
  let b := backwardMap E n r e e₀
  have ab (t : I) (z : upper E n r) :
      b (B.latitude (t,e (insertLayer E n r z))) = insertLayer _ n r (liftLat E n r t z) := by
    change pathsOn E n r (e.symm (e _)) t = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  refine ⟨⟨⟨a,b,?_,?_⟩,a.continuous,b.continuous⟩,rfl,ge⟩
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with ⟨z,h⟩|z
      · induction z using Quot.ind with
        | _ z =>
          rcases z with x|⟨t,z⟩
          · exact (kill E.suspend n r ⟨E.suspend.sec x,h⟩ (.inr ⟨x,rfl⟩)).symm
          · exact (congrArg b (ge t ⟨z,h⟩)).trans (ab t ⟨z,h⟩)
      · rfl
  · exact lat_ind B (p := fun z => a (b z) = z) (fun _ => rfl) (by
      intro t z
      obtain ⟨z,rfl⟩ := e.surjective z
      induction z using Quot.ind with
      | _ z =>
        rcases z with z|z
        · exact (congrArg a (ab t z)).trans (ge t z)
        · change a (b (B.latitude (t,e (layerSpace E n r).point))) = B.latitude (t,e (layerSpace E n r).point)
          rw [e₀,FibreStableCone.axis]
          rfl)

variable (D : Sectioned X)

abbrev Height (m : ℕ) :=
  {e : layerSpace (stage D m) n r ≃ₜ (stage (atPt (layerSpace D n r)) m).total //
    e (layerSpace (stage D m) n r).point = (stage (atPt (layerSpace D n r)) m).sec .unit}

def levels : ∀ m, Height n r D m
  | 0 => ⟨Homeomorph.refl _,rfl⟩
  | m+1 =>
    let e := levels m
    let h := nextLevel (stage D m) n r (B := stage (atPt (layerSpace D n r)) m) e.val e.property
    ⟨h.choose,h.choose_spec.1⟩

lemma levels_lat (m : ℕ) (t : I) (z : upper (stage D m) n r) :
    (levels n r D (m+1)).val (insertLayer _ n r (liftLat (stage D m) n r t z)) =
      (stage (atPt (layerSpace D n r)) m).latitude
        (t,(levels n r D m).val (insertLayer _ n r z)) :=
  (nextLevel (stage D m) n r (B := stage (atPt (layerSpace D n r)) m)
    (levels n r D m).val (levels n r D m).property).choose_spec.2 t z

end IndexGeometry.TOP08.CollapseComparison.LayerSuspension

namespace IndexGeometry.TOP08.CollapseComparison.QuotientCone
open P202.Cellular CellPages ThomFamily FibreEvaluationSpec SectionModel FibreCone
open CellPages.ThomIncidence DiskModel FibreThomTower
open FibreSectionModel.Layer (fromCone cBot cTop cAxis cone_ind)
open FibreStableCone (comp)
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

section
variable {D E F : DiskModel.Pointed.{u}} (w : Maps D E) (q : Maps E F)

/-- Universal property for the strict quotient, also applied to maps
into the space of paths. -/
structure QuotientLaw : Prop where
  kill : ∀ z, q.map (w.map z) = base F
  onto : Function.Surjective q.map
  descend : ∀ {Z : Type u} [TopologicalSpace Z] (f : C(E.total,Z)) (z : Z),
    (∀ x, f (w.map x) = z) → ∃ g : C(F.total,Z), ∀ y, g (q.map y) = f y

theorem collapse (C : Collar w) (Q : QuotientLaw w q) : Nonempty (Collapse w q) := by
  let a := fromCone w q (.const _ (base F)) (fun z => (Q.kill z).symm)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Subsingleton.elim _ _)
  let f := C.move.comp (show C(E.total,I × E.total) from ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩)
  obtain ⟨g,hg⟩ := Q.descend f (base (cone w)) (fun x => (C.rim 1 x).trans (cTop w x))
  have ge : g (base F) = base (cone w) :=
    (congrArg g (q.based .unit).symm).trans ((hg _).trans (C.pointed 1))
  let b : Maps F (cone w) := ⟨g,fun _ => Subsingleton.elim _ _,fun _ => ge,fun _ e => e.elim⟩
  have left : Track (comp b a) (ident _) :=
    ThomIncidence.flipTrack (Attachment.contract w _ C.move C.start (fun z => (hg z).symm)
      C.rim (fun _ _ => ge))
  let p := ((a.map.comp C.move).comp (⟨Prod.swap,continuous_swap⟩ :
    C(E.total × I,I × E.total))).curry
  obtain ⟨k,hk⟩ := Q.descend p (.const _ (base F))
    (fun x => ContinuousMap.ext fun t => congrArg a.map (C.rim t x))
  let K := k.uncurry.comp (⟨Prod.swap,continuous_swap⟩ : C(I × F.total,F.total × I))
  have eq (t : I) (y : E.total) : K (t,q.map y) = a.map (C.move (t,y)) :=
    DFunLike.congr_fun (hk y) t
  refine ⟨⟨⟨a,b,left,ThomIncidence.flipTrack ?_⟩,fun _ => rfl,fun _ _ => rfl⟩⟩
  refine ⟨K,?_,?_,fun _ _ => Subsingleton.elim _ _,?_,fun _ _ e => e.elim⟩
  · intro z
    obtain ⟨x,rfl⟩ := Q.onto z
    exact (eq 0 x).trans (congrArg a.map (C.start x))
  · intro z
    obtain ⟨x,rfl⟩ := Q.onto z
    exact (eq 1 x).trans (congrArg a.map (hg x).symm)
  · intro t x
    exact (congrArg (fun z => K (t,z)) (q.based x).symm).trans
      ((eq t _).trans ((congrArg a.map (C.pointed t)).trans (a.based x)))

theorem fromCells {J : Type u} {A B : J → DiskModel.Pointed.{u}} {v : ∀ i, Maps (B i) (A i)}
    (H : Attachment v w) (C : ∀ i, Collar (v i)) : Nonempty (Collar w) := by
  let g := ((cyl w).comp (⟨Prod.swap,continuous_swap⟩ : C(D.total × I,I × D.total))).curry
  let f := fun i => (((H.diskMap i).map.comp (C i).move).comp
    (⟨Prod.swap,continuous_swap⟩ : C((A i).total × I,I × (A i).total))).curry
  obtain ⟨k,hk,ek⟩ := H.extend g f (fun i z =>
    ContinuousMap.ext fun t => congrArg (H.diskMap i).map ((C i).rim t z))
  let K : C(I × E.total,(cone w).total) := k.uncurry.comp ⟨Prod.swap,continuous_swap⟩
  have r (t z) : K (t,w.map z) = cyl w (t,z) := DFunLike.congr_fun (hk z) t
  refine ⟨⟨K,?_,r,fun t => (congrArg (fun z => K (t,z)) (w.based .unit).symm).trans
    ((r t _).trans (cAxis w t _))⟩⟩
  intro z
  rcases H.cover z with ⟨x,rfl⟩|⟨i,x,rfl⟩
  · exact (r _ x).trans (cBot w x)
  · exact (DFunLike.congr_fun (ek i x) 0).trans (congrArg (H.diskMap i).map ((C i).start x))

end

variable {X V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)] (q : C(V,X))

lemma collar (hq : Fibration q) (j : ℤ) : Nonempty (Collar (advance q j)) := by
  by_cases hj : j ≤ 0
  · obtain ⟨d,hd⟩ : ∃ d : ℕ, j = -(d : ℤ) := ⟨(-j).toNat,by omega⟩
    subst j
    exact fromCells _ (Skeleton.attachment q d) fun i =>
      (DiskCollar.existsCollar _ (ThomLocalComparison.pullFib hq (chart d i))).some
  let w := advance q j
  refine ⟨⟨(incl w).map.comp ⟨Prod.snd,continuous_snd⟩,fun _ => rfl,?_,fun _ => (incl w).based _⟩⟩
  intro t z
  have e : z = base (atPt (thomOn q (skeleton X (-(j+1))))) := by
    induction z using TOP05.Cofiber.coneInd (plusMap (FilteredPairing.partProjection q
      (skeleton X (-(j+1))))) with
    | l z =>
      rcases z with x|x
      · exact False.elim (by obtain ⟨i,hi,_⟩ := Set.mem_iUnion₂.mp x.property; omega)
      · rfl
    | r t z =>
      rcases z with z|z
      · exact False.elim (by obtain ⟨i,hi,_⟩ := Set.mem_iUnion₂.mp z.val.1.property; omega)
      · exact JointGeometry.Spectra.Specs.coneCylinder_point _ _
  subst z
  exact (congrArg (incl w).map (w.based _)).trans ((incl w).based _ |>.trans (cAxis w t _).symm)

end IndexGeometry.TOP08.CollapseComparison.QuotientCone

namespace IndexGeometry.TOP08.CollapseComparison.QuotientCone
open P202.Cellular CellPages ThomFamily FibreEvaluationSpec SectionModel FibreCone
open CellPages.ThomIncidence DiskModel FibreThomTower JointGeometry.Spectra.Specs
open FibreFilteredPairing ThomFamilies
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {X V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)] (q : C(V,X)) (n r : ℤ)
local notation "A" => (skeleton X (-(r-n)))
local notation "B" => (skeleton X (-(r-n+1)))
local notation "D" => (fibreCone q)
local notation "Z" => (layerSpace (fibreCone q) n r)

def projectBase : Maps (atPt (thomOn q A)) (atPt Z) := by
  let a : C((restrict D A).total,upper D n r) :=
    ⟨fun z => ⟨z.val,Transport.nested (by omega) z.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let f := ThomFamilies.descend (U := Z) (restrict D A) ((insertLayer D n r).comp a)
    (fun x => LayerSuspension.kill D n r (a ((restrict D A).sec x)) (.inr ⟨x.val,rfl⟩))
  exact ptMap (f.comp (FibreFilteredPairing.Restriction.into q A))

lemma projection (z : upper D n r) :
    (projectBase q n r).map (FibreFilteredPairing.Closed.out q A z.val) = insertLayer D n r z := by
  let y : (restrict D A).total := ⟨z.val,by rw [show -(r-n) = n-r by omega]; exact z.property⟩
  let a : C((restrict D A).total,upper D n r) :=
    ⟨fun v => ⟨v.val,Transport.nested (by omega) v.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let f := ThomFamilies.descend (U := Z) (restrict D A) ((insertLayer D n r).comp a)
    (fun x => LayerSuspension.kill D n r (a ((restrict D A).sec x)) (.inr ⟨x.val,rfl⟩))
  exact congrArg f (FibreFilteredPairing.Restriction.left q A (closedSkeleton X _) ((restrict D A).collapse y))

lemma law : QuotientLaw (advance q (r-n)) (projectBase q n r) := by
  let w := advance q (r-n)
  let p := projectBase q n r
  have zero : p.map (thomOn q A).point = (Z).point := p.based .unit
  have h : B ⊆ A := Transport.nested (by omega)
  have hw (z) (hz : (fibreCone q).proj z ∈ B) :
      w.map (FibreFilteredPairing.Closed.out q B z) = FibreFilteredPairing.Closed.out q A z := FibreFilteredPairing.Closed.out_nat q h z hz
  constructor
  · intro x
    rw [← FibreFilteredPairing.Restriction.right q B (closedSkeleton X _) x]
    generalize FibreFilteredPairing.Restriction.into q B x = z
    induction z using sectionInd (restrict D B) with
    | pt => exact (congrArg p.map (w.based .unit)).trans zero
    | mk z =>
      let v : upper D n r :=
        ⟨z.val,by rw [← show -(r-n) = n-r by omega]; exact h z.property⟩
      exact (congrArg p.map (hw z.val z.property)).trans ((projection q n r v).trans
        (LayerSuspension.kill D n r v (.inl (by
          rw [← show -(r-n+1) = n-r-1 by omega]; exact z.property))))
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with z|z
      · exact ⟨_,projection q n r z⟩
      · exact ⟨_,zero⟩
  · intro Y _ f y hy
    have baseEq : f (thomOn q A).point = y :=
      (congrArg f (w.based .unit).symm).trans (hy _)
    let a : C(upper D n r,(restrict D A).total) :=
      ⟨fun v => ⟨v.val,by rw [show -(r-n) = n-r by omega]; exact v.property⟩,
        by apply Continuous.subtype_mk; exact continuous_subtype_val⟩
    let k := f.comp ((FibreFilteredPairing.Restriction.away q A (closedSkeleton X _)).hom.comp
      ((restrict D A).collapse.comp a))
    let g : C(Z,Y) := by
      refine ⟨Quot.lift (Sum.elim k (fun _ => y)) ?_,continuous_quot_lift _
        (k.continuous.sumElim continuous_const)⟩
      intro _ _ e
      cases e with
      | zero z hz =>
        rcases hz with hz|⟨x,hx⟩
        · have hb : (fibreCone q).proj z.val ∈ B := by
            rw [show -(r-n+1) = n-r-1 by omega]; exact hz
          exact (congrArg f (hw z.val hb).symm).trans (hy _)
        · change f (FibreFilteredPairing.Closed.out q A z.val) = _
          rw [hx]; exact baseEq
    refine ⟨g,?_⟩
    intro x
    rw [← FibreFilteredPairing.Restriction.right q A (closedSkeleton X _) x]
    generalize FibreFilteredPairing.Restriction.into q A x = z
    induction z using sectionInd (restrict D A) with
    | pt => exact baseEq.symm
    | mk z =>
      let v : upper D n r := ⟨z.val,by rw [← show -(r-n) = n-r by omega]; exact z.property⟩
      exact congrArg g (projection q n r v)
end IndexGeometry.TOP08.CollapseComparison.QuotientCone

namespace IndexGeometry.TOP08.CollapseComparison.LayerSuspension
open P202.Cellular ThomFamily FibreEvaluationSpec SectionModel
open scoped unitInterval
universe u
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {X : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  (D : Sectioned X) (n r : ℤ)

def onWord : ∀ m, Word m → upper D n r → upper (stage D m) n r
  | 0,_,z => z
  | m+1,w,z => liftLat (stage D m) n r w.1 (onWord m w.2 z)

lemma onWord_val (m : ℕ) (w : Word m) (z : upper D n r) :
    (onWord D n r m w z).val = atWord D m w z.val := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun y => (stage D m).latitude (w.1,y)) (ih w.2)

lemma onWord_eq (m : ℕ) (w : Word m) (z : upper D n r) :
    (levels n r D m).val (insertLayer _ n r (onWord D n r m w z)) =
      atWord (atPt (layerSpace D n r)) m w (insertLayer _ n r z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (levels_lat n r D m w.1 _).trans
      (congrArg (fun y => (stage (atPt (layerSpace D n r)) m).latitude (w.1,y)) (ih w.2))

/-- Reindex the quotient homeomorphism while keeping the outer
suspension coordinate fixed. -/
def offset (d : ℕ) : ∀ m,
    {e : layerSpace (stage D (d+m)) n r ≃ₜ (stage (atPt (layerSpace (stage D d) n r)) m).total //
      e (layerSpace _ n r).point = (stage (atPt (layerSpace (stage D d) n r)) m).sec .unit}
  | 0 => ⟨Homeomorph.refl _,rfl⟩
  | m+1 =>
    let e := offset d m
    let h := nextLevel (stage D (d+m)) n r (B := stage (atPt (layerSpace (stage D d) n r)) m)
      e.val e.property
    ⟨h.choose,h.choose_spec.1⟩

lemma offset_lat (d m : ℕ) (t : I) (z : upper (stage D (d+m)) n r) :
    (offset D n r d (m+1)).val (insertLayer _ n r (liftLat (stage D (d+m)) n r t z)) =
      (stage (atPt (layerSpace (stage D d) n r)) m).latitude
        (t,(offset D n r d m).val (insertLayer _ n r z)) :=
  (nextLevel (stage D (d+m)) n r (B := stage (atPt (layerSpace (stage D d) n r)) m)
    (offset D n r d m).val (offset D n r d m).property).choose_spec.2 t z

def reindex {E : Sectioned X} (m : ℕ) (h : E = stage D m) :
    {e : layerSpace E n r ≃ₜ (stage (atPt (layerSpace D n r)) m).total //
      e (layerSpace E n r).point = (stage (atPt (layerSpace D n r)) m).sec .unit} :=
  by subst E; exact levels n r D m

lemma reindex_word {E : Sectioned X} (m : ℕ) (h : E = stage D m)
    (w : Word m) (z : upper D n r) : ∃ y : upper E n r,
      HEq y.val (atWord D m w z.val) ∧
      (reindex D n r m h).val (insertLayer E n r y) =
        atWord (atPt (layerSpace D n r)) m w (insertLayer _ n r z) := by
  subst E
  exact ⟨onWord D n r m w z,heq_of_eq (onWord_val D n r m w z),onWord_eq D n r m w z⟩

end IndexGeometry.TOP08.CollapseComparison.LayerSuspension

namespace IndexGeometry.TOP08.CollapseComparison.QuotientCone
open P202.Cellular CellPages ThomFamily FibreEvaluationSpec SectionModel FibreCone
open CellPages.ThomIncidence DiskModel FibreThomTower JointGeometry.Spectra.Specs
open JointGeometry.Spectra.Specs
open LayerSuspension FilteredPairing.Transport CellPages.SectionIncidence
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {X V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)] (q : C(V,X))
  (O : Operations.{u}) (L : Cancellation O)

def isoOfHomeo {A : BasedSpace.{u}} {B : Sectioned pt.{u}}
    (e : A ≃ₜ B.total) (h : e A.point = B.sec .unit) : ThomIncidence.Comparison B (atPt A) where
  toMap := ⟨⟨e.symm,e.symm.continuous⟩,fun _ => rfl,fun _ => e.symm_apply_eq.mpr h.symm,
    fun _ h => h.elim⟩
  inv := ⟨⟨e,e.continuous⟩,fun _ => rfl,fun _ => h,fun _ h => h.elim⟩
  left := ⟨⟨Prod.snd,continuous_snd⟩,fun z => (e.apply_symm_apply z).symm,fun _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ h => h.elim⟩
  right := ⟨⟨Prod.snd,continuous_snd⟩,fun z => (e.symm_apply_apply z).symm,fun _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ h => h.elim⟩

theorem output (hq : Fibration q) (laws : FibreStableCone.StableConeLaws O L)
    (k l n : ℕ) (r i : ℤ) : Nonempty (Output q k l n O L r i) := by
  let m := k+i.toNat
  let D := fibreCone q
  let E := codomain q k i.toNat
  let A := skeleton X (-(r-n))
  let R := reindex D n r m (E := E) (flatten D k i.toNat)
  let J := isoOfHomeo (A := layerSpace E n r)
    (B := stage (atPt (layerSpace D n r)) m) R.val R.property
  let C := (collapse _ _ (collar q hq (r-n)).some (law q n r)).some
  let M := (C.stages O m).some
  let F := M.toComparison.thenMap J
  obtain ⟨e,he⟩ := shiftRoute O L q l laws k n r i
  have baseLaw (w : Word m) (z : thomOn q A) (v : CollapseComparison.upper D n r)
      (hv : (projectBase q n r).map z = insertLayer D n r v) :
      ∃ y : CollapseComparison.upper E n r, HEq y.val (atWord D m w v.val) ∧
      F.toMap.map ((incl (O.liftMap (advance q (r-n)) m)).map
        (atWord (atPt (thomOn q A)) m w z)) = insertLayer E n r y := by
    obtain ⟨y,hy,ey⟩ := reindex_word D n r m (E := E) (flatten D k i.toNat) w v
    refine ⟨y,hy,?_⟩
    apply R.val.symm_apply_eq.mpr
    refine (M.onIncl _).trans ?_
    refine (SectionIncidence.liftWord O (projectBase q n r) m w z).trans ?_
    exact (congrArg (atWord (atPt (layerSpace D n r)) m w) hv).trans ey.symm
  refine ⟨{
    shift := e
    route := he
    project := F.toMap
    side := fun t z => (congrArg J.toMap.map (M.onCyl t z)).trans (J.toMap.based .unit)
    centre_eq := ?_
    radius_eq := ?_
    detects := (F.iso O (src (n+k+l+(-i).toNat))).bijective
    reduction := fun j => (offset (bare q k) n r i.toNat j).val
    zero := fun _ => rfl
    based := fun j => (offset (bare q k) n r i.toNat j).property
    lat := offset_lat (bare q k) n r i.toNat }⟩
  · intro w x
    exact baseLaw w _ ⟨ThomFamily.centre q x.val,Transport.nested (by omega) x.property⟩ rfl
  · intro w t z
    have h : q z.val.2 ∈ A := z.property ▸ z.val.1.property
    exact baseLaw w _ ⟨radius q (t,z.val.2),Transport.nested (by omega) h⟩ rfl

end IndexGeometry.TOP08.CollapseComparison.QuotientCone

namespace IndexGeometry.TOP08.CollapseComparison.Encoding
open P202.Cellular CellPages CellPages.SectionIncidence ThomFamily FibreEvaluationSpec SectionModel
open Relative FibreSectionModel FibreSectionModel.Layer
open scoped unitInterval
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X : TopCat.{u}} {D E : Sectioned X} {A B : Set X} {h : A ⊆ B}

structure Flat (D E : Sectioned X) (h : A ⊆ B) where
  f : C(part D B,E.total)
  proj : ∀ z, E.proj (f z) = D.proj z.val
  sec : ∀ x, f (axisPoint D B x) = E.sec x.val
  zero : ∀ z : part D B, D.proj z.val ∈ A → f z = E.sec (D.proj z.val)

def Flat.toPair (u : Flat D E h) : OnPair D E h where
  f := u.f
  fibreMap := u.proj
  based := u.sec
  H := ⟨fun z => E.sec (D.proj z.2.val),
    E.sec.continuous.comp (D.proj.continuous.comp continuous_snd.subtype_val)⟩
  start z := (u.zero (emb D h z) z.property).symm
  stop _ := rfl
  fibre _ _ := E.law _
  axis _ x := congrArg E.sec (D.law x.val)

def partLat (D : Sectioned X) (t : I) (z : part D B) : part D.suspend B :=
  ⟨D.latitude (t,z.val),z.property⟩

def Flat.loop (u : Flat D.suspend E h) : Flat D (loops E) h := by
  let G : C(part D B × I,E.total) := u.f.comp
    ⟨fun z => partLat D z.2 z.1,(D.latitude.continuous.comp
      (continuous_snd.prodMk continuous_fst.subtype_val)).subtype_mk _⟩
  have p (z : part D B) (t : I) : E.proj (G (z,t)) = D.proj z.val := u.proj (partLat D t z)
  have e (z : part D B) (t : I) (a : t = 0 ∨ t = 1) : G (z,t) = E.sec (D.proj z.val) := by
    refine Eq.trans ?_ (u.sec ⟨D.proj z.val,z.property⟩)
    apply congrArg u.f
    apply Subtype.ext
    rcases a with rfl|rfl
    · exact Quot.sound (.left _)
    · exact Quot.sound (.right _)
  have loop (z : part D B) : G.curry z 0 = E.sec (E.proj (G.curry z 0)) ∧
      G.curry z 1 = G.curry z 0 ∧ ∀ t, E.proj (G.curry z t) = E.proj (G.curry z 0) :=
    ⟨(e z _ (.inl rfl)).trans (congrArg E.sec (p z 0).symm),
     (e z _ (.inr rfl)).trans (e z _ (.inl rfl)).symm,
     fun t => (p z t).trans (p z 0).symm⟩
  refine ⟨⟨_,G.curry.continuous.subtype_mk loop⟩,fun z => p z 0,?_,?_⟩
  · intro x
    exact Subtype.ext (ContinuousMap.ext fun t => (congrArg u.f (show
      partLat D t (axisPoint D B x) = axisPoint D.suspend B x from
      Subtype.ext (FibreStableCone.axis D t x.val))).trans (u.sec x))
  · intro z hz
    exact Subtype.ext (ContinuousMap.ext fun t => u.zero (partLat D t z) hz)

lemma word_over (D : Sectioned X) (m : ℕ) (w : Word m) (z) :
    (stage D m).proj (atWord D m w z) = D.proj z := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih w.2

def partWord (D : Sectioned X) (m : ℕ) (w : Word m) (z : part D B) : part (stage D m) B :=
  ⟨atWord D m w z.val,by rw [word_over]; exact z.property⟩

def Realizes (m : ℕ) (s : Flat (stage D m) E h) (g : Maps (stage (localObj D h) m) E) : Prop :=
  (∀ w z, g.map (atWord _ m w (piece D h z)) = s.f (partWord D m w z)) ∧
    ∀ w t z, g.map (atWord _ m w (edge D h (t,z))) = E.sec (D.proj z.val)

theorem realize (m : ℕ) (s : Flat (stage D m) E h) :
    ∃ g : Maps (stage (localObj D h) m) E, Realizes m s g := by
  induction m generalizing E with
  | zero => exact ⟨(pairEquiv D E h).symm s.toPair,fun _ _ => rfl,fun _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨g,a,b⟩ := ih (E := loops E) (Flat.loop (D := stage D m) s)
    let U := stage (localObj D h) m
    let f (z : U.total) : Path (E.sec (U.proj z)) (E.sec (U.proj z)) :=
      ⟨(g.map z).val,(g.map z).property.1.trans (congrArg E.sec (g.over z)),
        (g.map z).property.2.1.trans ((g.map z).property.1.trans (congrArg E.sec (g.over z)))⟩
    let v := FibreStableCone.build U E ∅ f
      (continuous_eval.comp ((continuous_subtype_val.comp
        (g.map.continuous.comp continuous_fst)).prodMk continuous_snd))
      (fun z t => ((g.map z).property.2.2 t).trans (g.over z))
      (fun x t => congrArg (fun y : LoopTotal E => y.val t) (g.based x))
      (fun _ e => e.elim)
    exact ⟨v,fun w z => congrArg (fun y : LoopTotal E => y.val w.1) (a w.2 z),
      fun w t z => congrArg (fun y : LoopTotal E => y.val w.1) (b w.2 t z)⟩

lemma atWord_ext (m : ℕ) {f g : Maps (stage D m) E}
    (a : ∀ w z, f.map (atWord D m w z) = g.map (atWord D m w z)) : f = g := by
  have all (m : ℕ) (z : (stage D m).total) : ∃ w y, z = atWord D m w y := by
    induction m with
    | zero => exact ⟨(),z,rfl⟩
    | succ m ih =>
      induction z using Quot.ind with
      | _ z =>
        rcases z with x|⟨t,z⟩
        · obtain ⟨w,_,_⟩ := ih ((stage D m).sec x)
          exact ⟨(0,w),D.sec x,(word_axis D (m+1) (0,w) x).symm⟩
        · obtain ⟨w,y,rfl⟩ := ih z
          exact ⟨(t,w),y,rfl⟩
  apply FibreStableCone.extMap
  intro z
  obtain ⟨w,z,rfl⟩ := all m z
  exact a w z

lemma unique {m : ℕ} {s : Flat (stage D m) E h} {g g' : Maps (stage (localObj D h) m) E}
    (a : Realizes m s g) (b : Realizes m s g') : g = g' := by
  apply atWord_ext
  intro w
  apply loc_ind
  · intro x
    rw [word_axis,g.based,g'.based]
  · exact fun z => (a.1 w z).trans (b.1 w z).symm
  · exact fun t z => (a.2 w t z).trans (b.2 w t z).symm

end IndexGeometry.TOP08.CollapseComparison.Encoding
namespace IndexGeometry.TOP08.CollapseComparison.Encoding
open P202.Cellular CellPages CellPages.SectionIncidence ThomFamily FibreEvaluationSpec SectionModel
open Relative FibreSectionModel FibreSectionModel.Layer FilteredPairing.Transport
open FibreStableCone (up_lat)
open scoped unitInterval
universe u
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {X U V : TopCat.{u}} [CWStructure X]
  (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (O : Operations.{u}) (r i : ℤ)

def toFlat {D E : Sectioned X} (s : PartialMap D E r) : Flat D E (stepIncl r) where
  f := ⟨fun z => (s.map ⟨z.val,Transport.nested (show r+1-1 ≤ r by omega) z.property⟩).val,
    by apply Continuous.subtype_val; apply s.map.continuous.comp; apply Continuous.subtype_mk; exact continuous_subtype_val⟩
  proj z := congrArg Subtype.val (s.over ⟨z.val,Transport.nested (show r+1-1 ≤ r by omega) z.property⟩)
  sec x := congrArg Subtype.val (s.based ⟨x.val,Transport.nested (show r+1-1 ≤ r by omega) x.property⟩)
  zero z hz := congrArg Subtype.val (s.vanishes ⟨z.val,Transport.nested (show r+1-1 ≤ r by omega)
    z.property⟩ hz)

theorem encode (m : ℕ) (s : strict p q k l r i m) :
    ∃! x, Encodes p q k l O r i m s x := by
  let D := source p l unitParam
  let A := localObj D (stepIncl r)
  let c := (-i).toNat+m
  obtain ⟨g,hg⟩ := realize (D := D) c (toFlat r s)
  let x := FibreStableCone.post O (stage A (-i).toNat) (pathIn O q k i)
    (cls (D := stage A (-i).toNat) (E := codomain q k i.toNat) m
      (renameMap (flatten A _ _).symm (flatten (bare q k) _ _).symm g))
  refine ⟨x,⟨g,?_,hg.2,rfl⟩,?_⟩
  · intro w z
    exact ⟨⟨_,Transport.nested (show r+1-1 ≤ r by omega) (partWord D c w z).property⟩,rfl,hg.1 w z⟩
  · rintro _ ⟨v,a,b,rfl⟩
    have e : v = g := by
      apply unique _ hg
      refine ⟨?_,b⟩
      intro w z
      obtain ⟨y,hy,eq⟩ := a w z
      exact eq.trans (congrArg (fun t => (s.map t).val) (Subtype.ext hy))
    rw [e]

def raised {D E : Sectioned X} [LocallyCompactSpace (TopCat.of (skeleton X r))]
    (s : PartialMap D E r) : PartialMap D.suspend E.suspend r := by
  let A := skeleton X r
  let R := (Extension.restrictionChange E A).iterate 1
  let J := Transport.outputAt D A 1
  let v := FibreStableCone.up s
  let f := v.map.comp J.map
  have e (z) : (restrict E A).suspend.proj (f z) = (restrict D.suspend A).proj z :=
    (v.over _).trans (J.over z)
  refine ⟨⟨fun z => ⟨R.down (f z),?_⟩,?_⟩,?_,?_,?_⟩
  · erw [R.proj]
    exact ((restrict E A).suspend.proj (f z)).property
  · exact (R.down.continuous.comp f.continuous).subtype_mk _
  · intro z
    exact Subtype.ext ((R.proj (f z)).trans (congrArg Subtype.val (e z)))
  · intro x
    apply Subtype.ext
    exact (congrArg R.down ((congrArg v.map (J.based x)).trans (v.based x))).trans (R.sec x)
  · intro z hz
    apply Subtype.ext
    have a : (restrict D A).suspend.proj (J.map z) ∈ Transport.oldPart X r := (J.over z).symm ▸ hz
    exact (congrArg R.down (v.vanishes _ a)).trans
      ((R.sec _).trans (congrArg (fun t : A => E.suspend.sec t.val) (J.over z)))

lemma raised_lat {D E : Sectioned X} [LocallyCompactSpace (TopCat.of (skeleton X r))]
    (s : PartialMap D E r) (t : I) (z : (restrict D (skeleton X r)).total) :
    ((raised r s).map ⟨D.latitude (t,z.val),z.property⟩).val =
      E.latitude (t,(s.map z).val) := by
  let A := skeleton X r
  let R := (Extension.restrictionChange E A).iterate 1
  let v := FibreStableCone.up s
  refine (congrArg (fun x => R.down (v.map x)) (Transport.outputAt_lat D A 0 t z)).trans ?_
  exact congrArg R.down (up_lat s t _)

lemma renameRaise {D E D' E' : Sectioned X} (a : D = D') (b : E = E') (f : Maps D E) :
    Raises (renameMap a b f) (renameMap (congrArg Sectioned.suspend a)
      (congrArg Sectioned.suspend b) (FibreStableCone.up f)) := by
  subst D' E'
  exact up_lat f

theorem encode_raise [LocallyCompactSpace (TopCat.of (skeleton X r))]
    (m : ℕ) (s : strict p q k l r i m) x (hx : Encodes p q k l O r i m s x) :
    Encodes p q k l O r i (m+1) (raised r s) x := by
  let D := source p l unitParam
  let A := localObj D (stepIncl r)
  let c := (-i).toNat+m
  let E := codomain q k (i.toNat+m)
  obtain ⟨g,u,v,rfl⟩ := hx
  refine ⟨FibreStableCone.up g,?_,?_,?_⟩
  · intro w z
    obtain ⟨y,hy,e⟩ := u w.2 z
    refine ⟨⟨(stage D c).latitude (w.1,y.val),y.property⟩,
      congrArg (fun z => (stage D c).latitude (w.1,z)) hy,?_⟩
    exact (up_lat g w.1 _).trans ((congrArg (fun z => E.latitude (w.1,z)) e).trans
      (raised_lat r s w.1 y).symm)
  · intro w t z
    exact (up_lat g w.1 _).trans ((congrArg (fun z => E.latitude (w.1,z)) (v w.2 t z)).trans
      (FibreStableCone.axis E w.1 _))
  · apply congrArg
    exact Quot.sound (.raise (renameRaise (flatten A (-i).toNat m).symm
      (flatten (bare q k) i.toNat m).symm g))

end IndexGeometry.TOP08.CollapseComparison.Encoding

namespace IndexGeometry.TOP08.CollapseComparison.Encoding
open P202.Cellular CellPages CellPages.SectionIncidence ThomFamily FibreEvaluationSpec SectionModel
open Relative FibreSectionModel FibreSectionModel.Layer Detection
open scoped unitInterval
universe u
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {X : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)] {D E : Sectioned X}
  (d : ℕ)

theorem deform (m : Mobile D) (k : Mobile E) (v : Maps (localObj D (stepIncl d)) E) :
    ∃ G : C(I × part D (SectionIncidence.upper X d),E.total),
      (∀ z, G (0,z) = v.map (piece D (stepIncl d) z)) ∧
      (∀ t z, E.proj (G (t,z)) = D.proj z.val) ∧
      (∀ t x, G (t,axisPoint D (SectionIncidence.upper X d) x) = E.sec x.val) ∧
      ∀ t z, G (t,emb D (stepIncl d) z) = v.map (edge D (stepIncl d) (t,z)) := by
  let h := stepIncl (X := X) d
  have disk (i : CellAt X d) :=
    let a := observe d v i
    let W := Prism.Dom d (chart d i) D
    let F : OverMap (chart d i) W E :=
      ⟨a.val.comp (includeBase W (rim d)).map,
        fun z => a.proj ((includeBase W (rim d)).map z),a.sec⟩
    Prism.extend d (chart d i) F (a.val.comp (Relative.cylinder W (rim d)))
      (fun z => congrArg a.val (cc0 W (rim d) z))
      (fun t z => a.proj (cc W (rim d) t z))
      (fun t x => (congrArg a.val (cca W (rim d) t x)).trans (a.sec _)) m k
  choose G st pr ax bd using disk
  let A := (v.map.comp (edge D h)).comp (onOld D d)
  let B := fun i => (G i).comp (onNew D d i)
  have hr (z) : timed D d z ∈ skeleton X d := inSkeleton D d z.2
  obtain ⟨L,⟨a,b⟩,_⟩ := attach (timed D d) d hr A B
    (fun i z hz => bd i z.val.2.1 ⟨(onNew D d i z).2,hz⟩)
  have laws (z : I × part D (SectionIncidence.upper X d)) :
      (z.1 = 0 → L z = v.map (piece D h z.2)) ∧ E.proj (L z) = D.proj z.2.val ∧
      ∀ x, z.2.val = D.sec x → L z = E.sec x := by
    revert z
    apply coverCases (timed D d) d hr
    · intro z
      rw [a]
      let y := (onOld D d z).2
      refine ⟨fun e => (congrArg (fun t => v.map (edge D h (t,y))) e).trans
        (congrArg v.map (edge0 D h y)),v.over _,?_⟩
      intro x e
      have hx : x ∈ lower X d := (congrArg D.proj e).trans (D.law x) ▸ y.property
      exact (congrArg (fun w => v.map (edge D h (z.val.1,w)))
        (show y = axisPoint D (lower X d) ⟨x,hx⟩ from Subtype.ext e)).trans
        ((congrArg v.map (edge_axis D h z.val.1 _)).trans (v.based x))
    · intro i z
      rw [b]
      let y := (onNew D d i z).2
      refine ⟨fun e => (congrArg (fun t => G i (t,y)) e).trans (st i y),
        (pr i _ y).trans y.property,?_⟩
      intro x e
      have hx := y.property.trans ((congrArg D.proj e).trans (D.law x))
      have ey : y = (Prism.Dom d (chart d i) D).sec y.val.1 :=
        Subtype.ext (Prod.ext rfl (e.trans (congrArg D.sec hx.symm)))
      exact (congrArg (fun w => G i (z.val.2.1,w)) ey).trans
        ((ax i _ _).trans (congrArg E.sec hx))
  exact ⟨L,fun z => (laws (0,z)).1 rfl,fun t z => (laws (t,z)).2.1,
    fun t x => (laws (t,_)).2.2 x.val rfl,
    fun t z => a ⟨(t,emb D h z),z.property⟩⟩

theorem flattenLocal (m : Mobile D) (k : Mobile E)
    (v : Maps (localObj D (stepIncl d)) E) :
    ∃ w : Maps (localObj D (stepIncl d)) E,
      ∃ H : C(I × (localObj D (stepIncl d)).total,E.total),
      (∀ z, H (0,z) = v.map z) ∧ (∀ z, H (1,z) = w.map z) ∧
      (∀ s z, E.proj (H (s,z)) = (localObj D (stepIncl d)).proj z) ∧
      (∀ s x, H (s,(localObj D (stepIncl d)).sec x) = E.sec x) ∧
      (∀ s t z, H (s,edge D (stepIncl d) (t,z)) = v.map (edge D (stepIncl d) (max t s,z))) ∧
      ∀ t z, w.map (edge D (stepIncl d) (t,z)) = E.sec (D.proj z.val) := by
  obtain ⟨G,st,pr,ax,old⟩ := deform d m k v
  let h := stepIncl (X := X) d
  let a : C(X,C(I,E.total)) := ⟨fun x => .const _ (E.sec x),
    ContinuousMap.continuous_const'.comp E.sec.continuous⟩
  let b := (G.comp (show C(part D (SectionIncidence.upper X d) × I,I × part D
    (SectionIncidence.upper X d)) from ⟨Prod.swap,continuous_swap⟩)).curry
  let c : C((I × part D (lower X d)) × I,E.total) :=
    ⟨fun z => v.map (edge D h (max z.1.1 z.2,z.1.2)),
      v.map.continuous.comp ((edge D h).continuous.comp
        ((continuous_fst.fst.max continuous_snd).prodMk continuous_fst.snd))⟩
  let F : C((localObj D h).total,C(I,E.total)) := by
    refine ⟨Quot.lift (Sum.elim (Sum.elim a b) c.curry) ?_,continuous_quot_lift _
      ((a.continuous.sumElim b.continuous).sumElim c.curry.continuous)⟩
    intro _ _ e
    apply ContinuousMap.ext
    intro t
    cases e with
    | based x => exact ax t x
    | bottom z => exact (congrArg (fun s => v.map (edge D h (s,z)))
        (max_eq_right (show (0:I) ≤ t from t.property.1))).trans (old t z).symm
    | top z =>
      exact (congrArg (fun s => v.map (edge D h (s,z)))
        (max_eq_left (show t ≤ (1:I) from t.property.2))).trans
        ((congrArg v.map (edge1 D h z)).trans (v.based _))
    | axis s x => exact (congrArg v.map (edge_axis D h (max s t) x)).trans (v.based _)
  have proj (t : I) (z) : E.proj (F z t) = (localObj D h).proj z := by
    refine loc_ind D h (p := fun y => E.proj (F y t) = (localObj D h).proj y) ?_ ?_ ?_ z
    · exact fun x => E.law x
    · exact pr t
    · exact fun s y => v.over (edge D h (max s t,y))
  let w : Maps (localObj D h) E :=
    ⟨⟨fun z => F z 1,(continuous_eval_const _).comp F.continuous⟩,
      proj 1,fun _ => rfl,fun _ e => e.elim⟩
  refine ⟨w,F.uncurry.comp ⟨Prod.swap,continuous_swap⟩,?_,fun _ => rfl,
    proj,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
  · apply loc_ind
    · exact fun x => (v.based x).symm
    · exact st
    · exact fun t z => congrArg (fun s => v.map (edge D h (s,z)))
        (max_eq_left (show (0:I) ≤ t from t.property.1))
  · intro t z
    exact (congrArg (fun s => v.map (edge D h (s,z)))
      (max_eq_right (show t ≤ (1:I) from t.property.2))).trans
      ((congrArg v.map (edge1 D h z)).trans (v.based _))
end IndexGeometry.TOP08.CollapseComparison.Encoding

namespace IndexGeometry.TOP08.CollapseComparison.Encoding
open P202.Cellular CellPages CellPages.SectionIncidence ThomFamily FibreEvaluationSpec SectionModel
open Relative FibreSectionModel FibreSectionModel.Layer Detection
open scoped unitInterval
universe u
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {D E : Sectioned X} {O : Operations.{u}} (J : Adjunction O) (r : ℤ)

include J in
theorem straightenLocal (hd : Mobile D) (he : Mobile E) (m : ℕ)
    (v : Maps (stage (localObj D (stepIncl r)) m) E) :
    ∃ g : Maps (stage (localObj D (stepIncl r)) m) E,
      ∃ H : C(I × (stage (localObj D (stepIncl r)) m).total,E.total),
      (∀ z, H (0,z) = v.map z) ∧ (∀ z, H (1,z) = g.map z) ∧
      (∀ s z, E.proj (H (s,z)) = (stage (localObj D (stepIncl r)) m).proj z) ∧
      (∀ s x, H (s,(stage (localObj D (stepIncl r)) m).sec x) = E.sec x) ∧
      (∀ s w t z, H (s,atWord _ m w (edge D (stepIncl r) (t,z))) =
        v.map (atWord _ m w (edge D (stepIncl r) (max t s,z)))) ∧
      ∀ w t z, g.map (atWord _ m w (edge D (stepIncl r) (t,z))) = E.sec (D.proj z.val) := by
  induction m generalizing E with
  | zero =>
    by_cases h : 0 ≤ r
    · obtain ⟨d,rfl⟩ : ∃ d : ℕ, r = ↑d := ⟨r.toNat,by omega⟩
      obtain ⟨g,H,a,b,c,d,e,hg⟩ := flattenLocal d hd he v
      exact ⟨g,H,a,b,c,d,fun s _ => e s,fun _ => hg⟩
    · have no (z : part D (skeleton X (r-1))) : False := by
        obtain ⟨j,hj,_⟩ := Set.mem_iUnion₂.mp z.property
        omega
      exact ⟨v,v.map.comp ⟨Prod.snd,continuous_snd⟩,fun _ => rfl,fun _ => rfl,
        fun _ => v.over,fun _ => v.based,fun _ _ _ z => (no z).elim,fun _ _ z => (no z).elim⟩
  | succ m ih =>
    obtain ⟨g,H,ha,hb,hp,hs,hedge,hg⟩ := ih he.loop (curried v)
    obtain ⟨u,hu⟩ := deloop J g
    have eg : curried u = g := FibreStableCone.extMap (fun z =>
      Subtype.ext (ContinuousMap.ext (fun t => hu t z)))
    let t : OverTrack (normal v).curry (normal u).curry :=
      ⟨H,ha,fun z => (hb z).trans (congrArg (fun v => MapRel.map v z) eg.symm),hp,hs⟩
    let T := overDeloop t
    exact ⟨u,T.H,T.start,T.stop,T.proj,T.sec,
      fun s w t z => congrArg (fun y : LoopTotal E => y.val w.1) (hedge s w.2 t z),
      fun w t z => (hu w.1 _).trans (congrArg (fun y : LoopTotal E => y.val w.1) (hg w.2 t z))⟩

def onPiece (D : Sectioned X) : OverMap (inclusionInt X r) (restrict D (skeleton X r))
    (localObj D (stepIncl r)) where
  val := (piece D (stepIncl r)).comp
    ⟨fun z => ⟨z.val,Transport.nested (show r ≤ r+1-1 by omega) z.property⟩,
      by apply Continuous.subtype_mk; exact continuous_subtype_val⟩
  proj _ := rfl
  sec x := piece_axis D _ ⟨x.val,Transport.nested (show r ≤ r+1-1 by omega) x.property⟩

variable [LocallyCompactSpace (TopCat.of (skeleton X r))]

def readPiece (D : Sectioned X) (m : ℕ) :
    OverMap (inclusionInt X r) (restrict (stage D m) (skeleton X r))
      (stage (localObj D (stepIncl r)) m) :=
  let a := (onPiece r D).iterate m
  let b := Transport.outputAt D (skeleton X r) m
  ⟨a.val.comp b.map,fun z => (a.proj _).trans (congrArg (inclusionInt X r) (b.over z)),
    fun x => (congrArg a.val (b.based x)).trans (a.sec x)⟩

lemma readWord (D : Sectioned X) (m : ℕ) (w : Word m)
    (z : part D (skeleton X (r+1-1))) (h : (stage D m).proj (atWord D m w z.val) ∈ skeleton X r) :
    (readPiece r D m).val ⟨atWord D m w z.val,h⟩ =
      atWord _ m w (piece D (stepIncl r) z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (congrArg ((onPiece r D).iterate (m+1)).val
      (Transport.outputAt_lat D _ m w.1 ⟨atWord D m w.2 z.val,h⟩)).trans
      (congrArg (fun u => (stage (localObj D (stepIncl r)) m).latitude (w.1,u)) (ih w.2 h))

lemma readVanishing (m : ℕ) (g : Maps (stage (localObj D (stepIncl r)) m) E)
    (hg : ∀ w t z, g.map (atWord _ m w (edge D (stepIncl r) (t,z))) = E.sec (D.proj z.val))
    (z : (restrict (stage D m) (skeleton X r)).total)
    (hz : (stage D m).proj z.val ∈ skeleton X (r-1)) :
    g.map ((readPiece r D m).val z) = E.sec ((stage D m).proj z.val) := by
  obtain ⟨w,y,e⟩ := allWords D m z.val
  have a := (congrArg (stage D m).proj e).trans (word_over D m w y)
  let u : part D (skeleton X (r-1)) := ⟨y,a ▸ hz⟩
  have b := readWord r D m w (emb D (stepIncl r) u) ((congrArg (stage D m).proj e) ▸ z.property)
  refine (congrArg g.map ((congrArg (readPiece r D m).val (Subtype.ext e)).trans b)).trans ?_
  rw [← edge0,hg]
  exact congrArg E.sec a.symm
where
  allWords (D : Sectioned X) (m : ℕ) (z : (stage D m).total) : ∃ w y, z = atWord D m w y := by
    induction m with
    | zero => exact ⟨(),z,rfl⟩
    | succ m ih =>
      induction z using Quot.ind with
      | _ z =>
        rcases z with x|⟨t,z⟩
        · obtain ⟨w,_,_⟩ := ih ((stage D m).sec x)
          exact ⟨(0,w),D.sec x,(word_axis D (m+1) (0,w) x).symm⟩
        · obtain ⟨w,y,rfl⟩ := ih z
          exact ⟨(t,w),y,rfl⟩

def readFlat (m : ℕ) (g : Maps (stage (localObj D (stepIncl r)) m) E)
    (hg : ∀ w t z, g.map (atWord _ m w (edge D (stepIncl r) (t,z))) = E.sec (D.proj z.val)) :
    PartialMap (stage D m) E r := by
  let a := (readPiece r D m).post g
  let s := a.read (Extension.restrictionChange E (skeleton X r)) (ident E)
  exact ⟨s.map,s.over,s.based,fun z hz => Subtype.ext (readVanishing r m g hg z hz)⟩

end IndexGeometry.TOP08.CollapseComparison.Encoding

namespace IndexGeometry.TOP08.CollapseComparison.Encoding
open P202.Cellular CellPages CellPages.SectionIncidence ThomFamily FibreEvaluationSpec SectionModel
open Relative FibreSectionModel FibreSectionModel.Layer FilteredPairing.Transport
open scoped unitInterval
universe u
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {D E : Sectioned X} {O : Operations.{u}} (J : Adjunction O)
  {p : C(U,X)} {q : C(V,X)} (k l : ℕ) (r i : ℤ)

lemma compactSkeleton (X : TopCat.{u}) [CWStructure X] [Finite (Σ j, Cell X j)] (r : ℤ) :
    CompactSpace (TopCat.of (skeleton X r)) := by
  suffices IsCompact (skeleton X r) from isCompact_iff_compactSpace.mp this
  by_cases h : 0 ≤ r
  · obtain ⟨d,rfl⟩ : ∃ d : ℕ, r = ↑d := ⟨r.toNat,by omega⟩
    rw [P202.Topology.skeletonIndexing]
    exact (ThomFamilies.Replacement.finiteStage X _).1
  · have e : skeleton X r = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨j,hj,_⟩ := Set.mem_iUnion₂.mp hx
      omega
    rw [e]; exact isCompact_empty

lemma renameBack {D' E' : Sectioned X} (a : D = D') (b : E = E') (f : Maps D E)
    (g : Maps D' E') (h : Track (renameMap a b f) g) :
    Track f (renameMap a.symm b.symm g) := by
  cases a; cases b; exact h

include J in
theorem represents (hp : Fibration p) (hq : Fibration q)
    (x : localGroup O (source p l unitParam) (target q k) r i) (N : ℕ) :
    ∃ m s, N ≤ m ∧ Encodes p q k l O r i m s x := by
  let D := source p l unitParam
  let A := localObj D (stepIncl r)
  let E := bare q k
  obtain ⟨y,rfl⟩ := (pathEquiv O hq k i (stage A (-i).toNat)).surjective x
  obtain ⟨m,hm,f,rfl⟩ := FibreFilteredPairing.late O _ _ y N
  let c := (-i).toNat+m
  let d := i.toNat+m
  let g := renameMap (flatten A (-i).toNat m) (flatten E i.toNat m) f
  have hd : Mobile D := sourceMobile hp l
  have he : Mobile (stage E d) := Mobile.stage (Mobile.stage (coneMobile q hq) k) d
  obtain ⟨u,H,h0,h1,pr,ax,_,e⟩ := straightenLocal J r hd he c g
  have t : Track g u := ⟨H,h0,h1,pr,ax,fun _ _ j => j.elim⟩
  letI := compactSkeleton X r
  letI : T2Space (TopCat.of (skeleton X r)) := inferInstanceAs (T2Space (skeleton X r))
  let s := readFlat r c u e
  refine ⟨m,s,hm,u,?_,e,?_⟩
  · intro w z
    have a : (stage D c).proj (atWord D c w z.val) ∈ skeleton X r := by
      rw [word_over]
      exact Transport.nested (show r+1-1 ≤ r by omega) z.property
    exact ⟨⟨_,a⟩,rfl,congrArg u.map (readWord r D c w z a).symm⟩
  · exact congrArg (FibreStableCone.post O (stage A (-i).toNat) (pathIn O q k i))
      (Quot.sound (.track (renameBack (flatten A (-i).toNat m) (flatten E i.toNat m) f u t)))
end IndexGeometry.TOP08.CollapseComparison.Encoding

namespace IndexGeometry.TOP08.CollapseComparison
open TOP05.Couples JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {O : Operations.{u}}
  {P : Precomposition O} {L : Cancellation O}
  {a : classes (bare p l) (n+k+l)}
  {S : SectionTower O P L p q k l unitParam} {T : FibreThomTower.ThomTower O L q l}

theorem strictMotions (hp : Fibration p) (hq : Fibration q) (k l n : ℕ) :
    ∃ (d₁ d₂ : C(sk X n,X)) (H : (inclusion X n).Homotopy d₁)
      (K : (inclusion X n).Homotopy d₂), productSkeleton d₁ d₂ n ∧
      Nonempty (Travels H K (source p l unitParam) (bare q k)) := by
  obtain ⟨d₁,d₂,h,⟨H⟩,⟨K⟩⟩ := skeletalDiagonal X n
  have : CompactSpace (sk X n) := Encoding.compactSkeleton X n
  have : T2Space (sk X n) := inferInstanceAs (T2Space (skeleton X n))
  obtain ⟨v⟩ := Transport.exists_of_mobile (sourceMobile hp l)
    (Mobile.stage (coneMobile q hq) k) H K
  exact ⟨d₁,d₂,H,K,h,⟨v.travels⟩⟩

/-- Assemble the disk conversions and the strict representative laws for
a comparison once its value on strict finite sections has been computed. -/
theorem modelOfFormula (hp : Fibration p) (hq : Fibration q)
    (M : TOP05.Couples.Comparison S.C (translate T.couple n))
    (A : Presentation (sectionDiagram O P L (source p l unitParam) (target q k)) S.C S.T)
    (B : Presentation (FibreThomTower.diagram O L q l) T.couple T.target)
    (C : Comparisons O P L (source p l unitParam) (target q k))
    (u : Lift p k l n O a) {d₁ d₂ : C(sk X n,X)}
    {H : (inclusion X n).Homotopy d₁} {K : (inclusion X n).Homotopy d₂}
    (h : productSkeleton d₁ d₂ n) (v : Travels H K (source p l unitParam) (bare q k))
    (Q : ∀ r i, Output q k l n O L r i)
    (ε : ℤ → ℤ → ℤ) (he : ∀ r i, ε r i = 1 ∨ ε r i = -1)
    (eval : ∀ r i m (s : strict p q k l r i m) x,
      Encodes p q k l O r i m s (rowAt S A C r i x) →
      ∃ g, (v.run ((-i).toNat+m) (i.toNat+m)).formula n r s g ∧
      LayerValue p q k l n O L u r i (Q r i) m g
        (ε r i • B.e (r-n) (i-n) (M.g r i x))) :
    Nonempty (Model p q k l n O P L a S T M) := by
  choose ins split single using fun b d => diskConversion O P L q l T B hq b d
  refine ⟨⟨A,B,C,sectionDisks S A C hp hq,fun _ _ _ => rfl,ins,split,single,
    u,d₁,d₂,H,K,h,v,Q,ε,he,?_,?_,?_,eval⟩⟩
  · intro r i x N
    exact Encoding.represents S.J k l r i hp hq (rowAt S A C r i x) N
  · intro r i m s
    let e := rowAt S A C r i
    obtain ⟨y,hy,uniq⟩ := Encoding.encode p q k l O r i m s
    refine ⟨e.symm y,?_,fun z hz => e.injective ((uniq (e z) hz).trans (e.apply_symm_apply y).symm)⟩
    change Encodes _ _ _ _ _ _ _ _ _ (e (e.symm y))
    rwa [e.apply_symm_apply]
  · intro r i m s x hx
    have : CompactSpace (TopCat.of (skeleton X r)) := Encoding.compactSkeleton X r
    have : T2Space (TopCat.of (skeleton X r)) := inferInstanceAs (T2Space (skeleton X r))
    exact ⟨Encoding.raised r s, Encoding.encode_raise p q k l O r i m s _ hx,
      fun t z => ⟨_,rfl,Encoding.raised_lat r s t z⟩⟩

end IndexGeometry.TOP08.CollapseComparison

namespace IndexGeometry.TOP08.CollapseComparison.FiniteLayer
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open FibreEvaluation FibreEvaluation.Composition
open FibreEvaluation.Towers (ops)
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pinch.stableGroup

variable {W X U V : TopCat.{u}}

def input (ι : C(W,X)) (D : Sectioned X) (m : ℕ) :
    Maps (stage (rebase ι D) m) (rebase ι (stage D m)) where
  map := ⟨changedInput ι D m, ((stage (rebase ι D) m).proj.continuous.prodMk
      ((rebaseChange ι D).forget.iterate m).val.continuous).subtype_mk _⟩
  «over» _ := rfl
  based w := Subtype.ext (Prod.ext ((stage (rebase ι D) m).law w)
    (((rebaseChange ι D).forget.iterate m).sec w))
  vanishes _ h := h.elim

def level {D : Sectioned X} (ι : C(W,X)) (R : Reduction (rebase ι D)) (c : ℕ)
    {Y : BasedSpace.{u}} {Z : Sectioned pt.{u}} (e : Y ≃ₜ Z.total)
    (h : e Y.point = Z.sec .unit) (g : BasedMap (rebase ι (stage D c)).reduced Y) :
    Maps (reducedStage (rebase ι D) c) Z := by
  let f := g.comp (induced (input ι D c))
  refine ⟨⟨fun z => e (f ((R.e c).symm z)), e.continuous.comp
    (f.hom.continuous.comp (R.e c).symm.continuous)⟩, fun _ => rfl,?_,fun _ j => j.elim⟩
  intro x
  change e (f ((R.e c).symm ((reducedStage (rebase ι D) c).sec .unit))) = Z.sec .unit
  rw [← R.based,Homeomorph.symm_apply_apply,BasedMap.point_eq,h]

lemma level_apply {D : Sectioned X} (ι : C(W,X)) (R : Reduction (rebase ι D)) (c : ℕ)
    {Y : BasedSpace.{u}} {Z : Sectioned pt.{u}} (e : Y ≃ₜ Z.total)
    (h : e Y.point = Z.sec .unit) (g : BasedMap (rebase ι (stage D c)).reduced Y) (z) :
    (level ι R c e h g).map (R.e c ((stage (rebase ι D) c).collapse z)) =
      e (g ((rebase ι (stage D c)).collapse (changedInput ι D c z))) :=
  congrArg (fun x => e ((g.comp (induced (input ι D c))) x)) ((R.e c).symm_apply_apply _)

def castSource {A B Z : Sectioned pt.{u}} (e : A = B) : Stable A Z ∅ → Stable B Z ∅ :=
  fun x => e ▸ x

lemma cast_cls {A B Z : Sectioned pt.{u}} (e : A = B) (m : ℕ)
    (v : Maps (stage A m) (stage Z m)) :
    castSource e (cls (D := A) (E := Z) m v) =
      cls (D := B) (E := Z) m (renameMap (congrArg (fun X => stage X m) e) rfl v) := by
  cases e; rfl

lemma compose_cast {A B C D E : Sectioned pt.{u}} (a : A = B) (b : C = D)
    (v : Maps A C) (f : Maps C E) :
    FibreStableCone.comp (renameMap b rfl f) (renameMap a b v) =
      renameMap a rfl (FibreStableCone.comp f v) := by
  cases a; cases b; rfl

lemma cast_cancel {A B C D : Sectioned pt.{u}} (a : A = B) (b : C = D)
    (v : Maps A C) : renameMap a.symm b.symm (renameMap a b v) = v := by
  cases a; cases b; rfl

lemma cast_trans {A B C D : Sectioned pt.{u}} (a : A = B) (b : B = C)
    (v : Maps A D) : renameMap b rfl (renameMap a rfl v) = renameMap (a.trans b) rfl v := by
  cases a; cases b; rfl

def applyAt {D Z : Sectioned pt.{u}} (d j m : ℕ) (b : Stable (sphere d) D ∅)
    (f : Maps (stage D (j+m)) (stage Z m)) : Stable (sphere (d+j)) Z ∅ :=
  castSource (flatten (atPt (TOP05.Spaces.plus pt)) d j)
    (act (stage (sphere d) j) (cls (D := stage D j) (E := Z) m
      (renameMap (flatten D j m).symm rfl f)) (raiseBoth (sphere d) D j b))

lemma applyAt_cls {D Z : Sectioned pt.{u}} (d j m : ℕ)
    (v : Maps (stage (sphere d) (j+m)) (stage D (j+m)))
    (f : Maps (stage D (j+m)) (stage Z m)) :
    applyAt (Z := Z) d j m (cls (D := sphere d) (E := D) (j+m) v) f =
      cls (D := sphere (d+j)) (E := Z) m
        (renameMap (liftSphere d j m) rfl (FibreStableCone.comp f v)) := by
  let w := renameMap (flatten (sphere d) j m).symm (flatten D j m).symm v
  have e : raiseBoth (sphere d) D j (cls (D := sphere d) (E := D) (j+m) v) =
      cls (D := stage (sphere d) j) (E := stage D j) m w := by
    apply (raiseBoth (sphere d) D j).symm.injective
    rw [AddEquiv.symm_apply_apply,unshift]
    exact congrArg (cls (D := sphere d) (E := D) (j+m))
      (cast_cancel (flatten (sphere d) j m).symm (flatten D j m).symm v).symm
  unfold applyAt
  rw [e,act_cls,cast_cls]
  unfold w
  rw [compose_cast,cast_trans]

end IndexGeometry.TOP08.CollapseComparison.FiniteLayer

namespace IndexGeometry.TOP08.CollapseComparison.FiniteLayer
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open FibreEvaluation.ReductionMaps
open scoped Classical
universe u
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {X U V : TopCat.{u}} [CWStructure X]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {O : Operations.{u}}
  {L : Cancellation O} {r i : ℤ} {a : classes (bare p l) (n+k+l)}
  (B : Lift p k l n O a) (Q : Output q k l n O L r i) (m : ℕ)
  (g : BasedMap (rebase (inclusion X n) (domain p l ((-i).toNat+m))).reduced
      (layerSpace (codomain q k (i.toNat+m)) n r))

def value : (FibreThomTower.diagram O L q l).E (r-n) (i-n) :=
  let Z := atPt (layerSpace (codomain q k i.toNat) n r)
  let f := level (inclusion X n) B.reduction ((-i).toNat+m) (Z := stage Z m)
    (Q.reduction m) (Q.based m) g
  Q.shift.middle.symm (Function.surjInv Q.detects.2
    (applyAt (Z := Z) (n+k+l) (-i).toNat m B.b f))

theorem realizes : LayerValue p q k l n O L B r i Q m g (value B Q m g) := by
  let Z := atPt (layerSpace (codomain q k i.toNat) n r)
  let f := level (inclusion X n) B.reduction ((-i).toNat+m) (Z := stage Z m)
    (Q.reduction m) (Q.based m) g
  intro v hv
  refine ⟨f,level_apply _ _ _ _ _ _ ,?_⟩
  unfold value
  dsimp only
  rw [Q.shift.middle.apply_symm_apply]
  refine (Function.surjInv_eq Q.detects.2 _).trans ?_
  rw [hv]
  exact applyAt_cls (Z := Z) (n+k+l) (-i).toNat m v f

theorem unique_of_stage
    (v : Maps (stage (sphere (n+k+l)) ((-i).toNat+m))
      (reducedStage (rebase (inclusion X n) (source p l unitParam)) ((-i).toNat+m)))
    (hv : B.b = cls (D := sphere (n+k+l)) (E := FilteredPairing.R _) ((-i).toNat+m) v)
    {x y} (hx : LayerValue p q k l n O L B r i Q m g x)
    (hy : LayerValue p q k l n O L B r i Q m g y) : x = y := by
  obtain ⟨f,hf,ex⟩ := hx v hv
  obtain ⟨j,hj,ey⟩ := hy v hv
  have e : f = j := by
    apply FibreStableCone.extMap
    intro z
    induction z using reduced_ind B.reduction ((-i).toNat+m) with
    | base => exact (f.based _).trans (j.based _).symm
    | mk z => exact (hf z).trans (hj z).symm
  subst j
  exact Q.shift.middle.injective (Q.detects.1 (ex.trans ey.symm))

end IndexGeometry.TOP08.CollapseComparison.FiniteLayer

namespace IndexGeometry.TOP08.CollapseComparison.FiniteLayer
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open FibreEvaluation.ReductionMaps
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {W X : TopCat.{u}} [CWStructure X] {D E : Sectioned X}
  {ι d₁ d₂ : C(W,X)} {H : ι.Homotopy d₁} {K : ι.Homotopy d₂}
  (V : Travels H K D E) {a b : ℕ} {n r : ℤ}
  {s : PartialMap (stage D a) (stage E b) r}
  {s' : PartialMap (stage D (a+1)) (stage E (b+1)) r}
  {g : BasedMap (rebase ι (stage D a)).reduced (layerSpace (stage E b) n r)}
  {g' : BasedMap (rebase ι (stage D (a+1))).reduced (layerSpace (stage E (b+1)) n r)}

theorem rectangle_lat
    (hs : ∀ t (z : (restrict (stage D a) (skeleton X r)).total), (s'.map ⟨(stage D a).latitude (t,z.val),z.property⟩).val =
      (stage E b).latitude (t,(s.map z).val))
    (hg : (V.run a b).formula n r s g)
    (hg' : (V.run (a+1) (b+1)).formula n r s' g')
    (t : I) (z : rectangle (rebase ι (stage D a)) d₁ d₂ n r) :
    ∃ u : upper (stage E b) n r,
      g ((rebase ι (stage D a)).collapse z.val) = insertLayer _ n r u ∧
      g' ((rebase ι (stage D (a+1))).collapse (Transport.latInput t z.val)) =
        insertLayer _ n r ⟨(stage E b).latitude (t,u.val),u.property⟩ := by
  obtain ⟨v,y,w,u,ev,ey,ew,eu,eq⟩ := hg.2 z
  obtain ⟨v',y',w',u',ev',ey',ew',eu',eq'⟩ := hg'.2 ⟨Transport.latInput t z.val,z.property⟩
  refine ⟨u,eq,eq'.trans (congrArg (insertLayer _ n r) (Subtype.ext ?_))⟩
  have hv : v' = ⟨(stage D a).latitude (t,v.val),v.property⟩ := by
    apply Subtype.ext
    refine ev'.trans ?_
    rw [V.sameIn,← V.sameIn (a+1) b]
    exact (V.input a b 1 t z.val).trans (congrArg (fun x => (stage D a).latitude (t,x)) ev.symm)
  have hy : y' = ⟨(y.val.1,(stage E b).latitude (t,y.val.2)),y.property⟩ := by
    apply Subtype.ext
    rw [ey',hv,hs]
    change _ = (y.val.1,(stage E b).latitude (t,y.val.2))
    rw [ey]
    rfl
  have hw : w' = Transport.latInput t w := by
    apply Subtype.ext
    rw [ew',hy,V.sameBack,← V.sameBack a (b+1),V.back]
    change _ = (w.val.1,(stage E b).latitude (t,w.val.2))
    rw [ew]
    rfl
  refine eu'.trans ?_
  rw [hw,V.sameOut,← V.sameOut a (b+1)]
  exact (V.output a b 1 t w).trans (congrArg (fun x => (stage E b).latitude (t,x)) eu.symm)

end IndexGeometry.TOP08.CollapseComparison.FiniteLayer

namespace IndexGeometry.TOP08.CollapseComparison.FiniteLayer
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open FibreEvaluation.ReductionMaps
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

lemma reindex {X : TopCat.{u}} {D E F : Sectioned X} (e : D = E)
    {f : Maps D F} {g : Maps D.suspend F.suspend} (h : Raises f g) :
    Raises (renameMap e rfl f) (renameMap (congrArg Sectioned.suspend e) rfl g) := by
  cases e; exact h

lemma applyAt_raise {D Z : Sectioned pt.{u}} (d j m : ℕ) (b : Stable (sphere d) D ∅)
    {f : Maps (stage D (j+m)) (stage Z m)}
    {f' : Maps (stage D (j+(m+1))) (stage Z (m+1))} (e : Raises f f') :
    applyAt (Z := Z) d j m b f = applyAt (Z := Z) d j (m+1) b f' := by
  unfold applyAt
  exact congrArg (fun x : Stable (stage D j) Z ∅ =>
    castSource (flatten (atPt (TOP05.Spaces.plus pt)) d j)
      (FibreEvaluation.Composition.act (stage (sphere d) j) x
        (FibreEvaluation.Composition.raiseBoth (sphere d) D j b)))
    (Quot.sound (.raise (reindex (flatten D j m).symm e)))

variable {X U V : TopCat.{u}} [CWStructure X]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {O : Operations.{u}}
  {L : Cancellation O} {r i : ℤ} {a : classes (bare p l) (n+k+l)}
  (B : Lift p k l n O a) (Q : Output q k l n O L r i)
  {d₁ d₂ : C(sk X n,X)} {H : (inclusion X n).Homotopy d₁} {K : (inclusion X n).Homotopy d₂}
  (Vv : Travels H K (source p l unitParam) (bare q k)) (h : productSkeleton d₁ d₂ n)
  (m : ℕ)
  {g : BasedMap (rebase (inclusion X n) (domain p l ((-i).toNat+m))).reduced
      (layerSpace (codomain q k (i.toNat+m)) n r)}
  {g' : BasedMap (rebase (inclusion X n) (domain p l ((-i).toNat+(m+1)))).reduced
      (layerSpace (codomain q k (i.toNat+(m+1))) n r)}

include h in
theorem value_raise {s : strict p q k l r i m} {s' : strict p q k l r i (m+1)}
    (hs : ∀ t (z : (restrict (domain p l ((-i).toNat+m)) (skeleton X r)).total),
      (s'.map ⟨(domain p l ((-i).toNat+m)).latitude (t,z.val),z.property⟩).val =
        (codomain q k (i.toNat+m)).latitude (t,(s.map z).val))
    (hg : (Vv.run ((-i).toNat+m) (i.toNat+m)).formula n r s g)
    (hg' : (Vv.run ((-i).toNat+(m+1)) (i.toNat+(m+1))).formula n r s' g') :
    value B Q m g = value B Q (m+1) g' := by
  let D := rebase (inclusion X n) (source p l unitParam)
  let Z := atPt (layerSpace (codomain q k i.toNat) n r)
  let c := (-i).toNat+m
  let f := level (inclusion X n) B.reduction c (Z := stage Z m)
    (Q.reduction m) (Q.based m) g
  let j := level (inclusion X n) B.reduction (c+1) (Z := stage Z (m+1))
    (Q.reduction (m+1)) (Q.based (m+1)) g'
  suffices Raises f j from congrArg (fun x => Q.shift.middle.symm (Function.surjInv Q.detects.2 x))
    (applyAt_raise (Z := Z) (n+k+l) (-i).toNat m B.b this)
  intro t w
  induction w using reduced_ind B.reduction c with
  | base =>
    change j.map ((reducedStage D c).latitude (t,(reducedStage D c).sec .unit)) = _
    rw [FibreStableCone.axis,f.based,FibreStableCone.axis]
    exact j.based _
  | mk z =>
    refine (congrArg j.map (B.reduction.lat c t z).symm).trans ?_
    unfold j f
    rw [level_apply,level_apply]
    let y := changedInput (inclusion X n) (source p l unitParam) c z
    have hy := Set.eq_univ_iff_forall.mp
      (rectangleCover (rebase (inclusion X n) (domain p l c)) d₁ d₂ n r h) y
    rcases hy with good|old
    · obtain ⟨u,e,e'⟩ := rectangle_lat Vv hs hg hg' t ⟨y,good⟩
      exact (congrArg (Q.reduction (m+1)) e').trans ((Q.lat m t u).trans
        (congrArg (fun x => (stage Z m).latitude (t,Q.reduction m x)) e.symm))
    · exact (congrArg (Q.reduction (m+1)) (hg'.1 (Transport.latInput t y) old)).trans
        ((Q.based (m+1)).trans ((FibreStableCone.axis (stage Z m) t .unit).symm.trans
          (congrArg (fun x => (stage Z m).latitude (t,x))
            ((congrArg (Q.reduction m) (hg.1 y old)).trans (Q.based m)).symm)))

end IndexGeometry.TOP08.CollapseComparison.FiniteLayer

namespace IndexGeometry.TOP08.CollapseComparison.Encoding
open P202.Cellular CellPages CellPages.SectionIncidence ThomFamily FibreEvaluationSpec SectionModel
open Relative FibreSectionModel FibreSectionModel.Layer FilteredPairing.Transport
open scoped unitInterval
universe u
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {X : TopCat.{u}} {D E : Sectioned X}

abbrev Vertical (E : Sectioned X) :=
  {γ : C(I,E.total) // ∀ t, E.proj (γ t) = E.proj (γ 0)}

def vertical (E : Sectioned X) : Sectioned X where
  total := TopCat.of (Vertical E)
  proj := ⟨fun z => E.proj (z.val 0),
    E.proj.continuous.comp ((continuous_eval_const _).comp continuous_subtype_val)⟩
  sec := ⟨fun x => ⟨.const _ (E.sec x), fun _ => rfl⟩,
    (ContinuousMap.continuous_const'.comp E.sec.continuous).subtype_mk _⟩
  law := E.law

lemma verticalMobile (m : Mobile E) : Mobile (vertical E) := by
  intro Y _ f g J
  obtain ⟨a⟩ := m J
  let W := Graph f (vertical E).proj
  let v (w : W) (t : I) : Graph f E.proj :=
    ⟨(w.val.1,w.val.2.val t),w.property.trans (w.val.2.property t).symm⟩
  have cw : Continuous (fun w : W => w.val.2) := continuous_subtype_val.snd
  have cv : Continuous (fun z : (vertical E).total => z.val) := continuous_subtype_val
  let K : C(W × I,E.total) := ⟨fun z => a.move (v z.1 z.2),
    a.move.continuous.comp ((continuous_fst.subtype_val.fst.prodMk
      (continuous_eval.comp (((cv.comp cw).comp continuous_fst).prodMk
        continuous_snd))).subtype_mk _)⟩
  let h (w : W) : Vertical E :=
    ⟨K.curry w,fun t => (a.proj (v w t)).trans (a.proj (v w 0)).symm⟩
  refine ⟨⟨⟨h,K.curry.continuous.subtype_mk _⟩,?_,?_,?_⟩⟩
  · exact fun w => a.proj (v w 0)
  · exact fun y => Subtype.ext (ContinuousMap.ext fun _ => a.sec y)
  · exact fun w hw => Subtype.ext (ContinuousMap.ext fun t => a.fixed (v w t) hw)

variable [CWStructure X] [Finite (Σ j, Cell X j)] (r : ℤ)
  [LocallyCompactSpace (TopCat.of (skeleton X r))] (m : ℕ)

lemma readTrack {f g : Maps (stage (localObj D (stepIncl r)) m) E}
    (hf : ∀ w t z, f.map (atWord _ m w (edge D (stepIncl r) (t,z))) = E.sec (D.proj z.val))
    (hg : ∀ w t z, g.map (atWord _ m w (edge D (stepIncl r) (t,z))) = E.sec (D.proj z.val))
    (F : C(I × (stage (localObj D (stepIncl r)) m).total,E.total))
    (h0 : ∀ z, F (0,z) = f.map z) (h1 : ∀ z, F (1,z) = g.map z)
    (pr : ∀ t z, E.proj (F (t,z)) = (stage (localObj D (stepIncl r)) m).proj z)
    (ax : ∀ t x, F (t,(stage (localObj D (stepIncl r)) m).sec x) = E.sec x)
    (ed : ∀ a w t z, F (a,atWord _ m w (edge D (stepIncl r) (t,z))) = E.sec (D.proj z.val)) :
    Track (readFlat r m f hf) (readFlat r m g hg) := by
  let A := (readPiece r D m)
  let v (t : I) : Maps (stage (localObj D (stepIncl r)) m) E :=
    ⟨⟨fun z => F (t,z), F.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      pr t,ax t,fun _ e => e.elim⟩
  let s := fun t => readFlat r m (v t) (ed t)
  have c : Continuous (fun z : I × (restrict (stage D m) (skeleton X r)).total =>
      (s z.1).map z.2) :=
    Continuous.subtype_mk (F.continuous.comp
      (continuous_fst.prodMk (A.val.continuous.comp continuous_snd))) _
  exact ⟨⟨_,c⟩,fun z => Subtype.ext (h0 (A.val z)),fun z => Subtype.ext (h1 (A.val z)),
    fun t => (s t).over,fun t => (s t).based,fun t => (s t).vanishes⟩
end IndexGeometry.TOP08.CollapseComparison.Encoding

namespace IndexGeometry.TOP08.CollapseComparison.Encoding
open P202.Cellular CellPages CellPages.SectionIncidence ThomFamily FibreEvaluationSpec SectionModel
open Relative FibreSectionModel FibreSectionModel.Layer FilteredPairing.Transport
open scoped unitInterval
universe u
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {X : TopCat.{u}} {D E : Sectioned X}


variable [CWStructure X] [Finite (Σ j, Cell X j)] (r : ℤ)
  [LocallyCompactSpace (TopCat.of (skeleton X r))] (m : ℕ)

/-- A homotopy of cone maps between flat representatives induces a homotopy
of the strict sections. The endpoint corrections stay zero on the boundary. -/
theorem strictTrack {O : Operations.{u}} (J : Adjunction O) (hd : Mobile D) (he : Mobile E)
    {f g : Maps (stage (localObj D (stepIncl r)) m) E}
    (hf : ∀ w t z, f.map (atWord _ m w (edge D (stepIncl r) (t,z))) = E.sec (D.proj z.val))
    (hg : ∀ w t z, g.map (atWord _ m w (edge D (stepIncl r) (t,z))) = E.sec (D.proj z.val))
    (h : Track f g) : Track (readFlat r m f hf) (readFlat r m g hg) := by
  obtain ⟨F,h0,h1,pr,ax,_⟩ := h
  let A := stage (localObj D (stepIncl r)) m
  let B : C(A.total,C(I,E.total)) := (F.comp (show C(A.total × I,I × A.total)
    from ⟨Prod.swap,continuous_swap⟩)).curry
  let v : Maps A (vertical E) :=
    ⟨⟨fun z => ⟨B z,fun t => (pr t z).trans (pr 0 z).symm⟩,B.continuous.subtype_mk _⟩,
      pr 0,fun x => Subtype.ext (ContinuousMap.ext fun t => ax t x),fun _ j => j.elim⟩
  obtain ⟨u,G,e0,e1,proj,base,ed,flat⟩ := straightenLocal J r hd (verticalMobile he) m v
  let ev (t : I) : C((vertical E).total,E.total) :=
    ⟨fun z => z.val t,(continuous_eval_const _).comp continuous_subtype_val⟩
  let k (t : I) : Maps A E :=
    ⟨(ev t).comp u.map,fun z => ((u.map z).property t).trans (u.over z),
      fun x => congrArg (ev t) (u.based x),fun _ j => j.elim⟩
  have hk (s : I) (w : Word m) t z : (k s).map (atWord _ m w (edge D (stepIncl r) (t,z))) =
      E.sec (D.proj z.val) := congrArg (ev s) (flat w t z)
  have side (a : I) (j : Maps A E)
      (hj : ∀ w t z, j.map (atWord _ m w (edge D (stepIncl r) (t,z))) = E.sec (D.proj z.val))
      (start : ∀ z, F (a,z) = j.map z) :
      Track (readFlat r m j hj) (readFlat r m (k a) (hk a)) :=
    readTrack r m hj (hk a) ((ev a).comp G)
      (fun z => (congrArg (ev a) (e0 z)).trans (start z))
      (fun z => congrArg (ev a) (e1 z))
      (fun t z => ((G (t,z)).property a).trans (proj t z))
      (fun t x => congrArg (ev a) (base t x))
      (fun s w t z => (congrArg (ev a) (ed s w t z)).trans
        ((start _).trans (hj w (max t s) z)))
  let R := FibreEvaluation.Pinch.rel (restrict (stage D m) (skeleton X r))
    (restrict E (skeleton X r)) {x | x.val ∈ skeleton X (r-1)}
  refine R.trans (side 0 f hf h0) (R.trans ?_ (R.symm (side 1 g hg h1)))
  let C : C(I × A.total,E.total) := ⟨fun z => (u.map z.2).val z.1,
    continuous_eval.comp ((continuous_subtype_val.comp
      (u.map.continuous.comp continuous_snd)).prodMk continuous_fst)⟩
  exact readTrack r m (hk 0) (hk 1) C (fun _ => rfl) (fun _ => rfl)
    (fun t => (k t).over) (fun t => (k t).based) hk

end IndexGeometry.TOP08.CollapseComparison.Encoding

namespace IndexGeometry.TOP08.CollapseComparison.FiniteLayer
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open FibreEvaluation FibreEvaluation.Pinch FibreEvaluation.ReductionMaps
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem descendEq {X : TopCat.{u}} {D E : Sectioned X} {Y : Type*}
    (P : ∀ m, Maps (stage D m) (stage E m) → Y → Prop)
    (step : ∀ m f y, P m f y → ∃ g, Raises f g ∧ P (m+1) g y)
    (path : ∀ m f g x y, P m f x → P m g y → Track f g → x = y)
    {m n f g x y} (hf : P m f x) (hg : P n g y)
    (e : cls (D := D) (E := E) m f = cls (D := D) (E := E) n g) : x = y := by
  let R (z : Rep D E ∅) := P z.1 z.2
  have iter (z : Rep D E ∅) (v : Y) (h : R z v) (i : ℕ) : R (nextRep^[i] z) v := by
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      let w := nextRep^[i] z
      obtain ⟨u,hu,pu⟩ := step w.1 w.2 v ih
      have eq : (FibreStableCone.lift_stage w.2).choose = u :=
        FibreStableCone.extLat fun t a =>
          ((FibreStableCone.lift_stage w.2).choose_spec t a).trans (hu t a).symm
      change P (w.1+1) (FibreStableCone.lift_stage w.2).choose v
      rw [eq]; exact pu
  obtain ⟨i,j,h⟩ := common_witness (a := ⟨m,f⟩) (b := ⟨n,g⟩) e
  have a := iter ⟨m,f⟩ x hf i
  have b := iter ⟨n,g⟩ y hg j
  generalize nextRep^[i] (⟨m,f⟩ : Rep D E ∅) = z, nextRep^[j] (⟨n,g⟩ : Rep D E ∅) = w at a b h
  cases h with
  | related t => exact path _ _ _ _ _ a b t

variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {O : Operations.{u}}
  {L : Cancellation O} {r i : ℤ} {a : classes (bare p l) (n+k+l)}
  (B : Lift p k l n O a) (Q : Output q k l n O L r i)
  {d₁ d₂ : C(sk X n,X)} {H : (inclusion X n).Homotopy d₁} {K : (inclusion X n).Homotopy d₂}
  [LocallyCompactSpace (sk X n)]
  (T : Transport (source p l unitParam) (bare q k) H K) (h : productSkeleton d₁ d₂ n)

def selected (r i : ℤ) (m : ℕ) (s : strict p q k l r i m) :=
  ((T.bi ((-i).toNat+m) (i.toNat+m)).layer n r h s).choose

theorem selectedFormula (r i : ℤ) (m : ℕ) (s : strict p q k l r i m) :
    (T.travels.run ((-i).toNat+m) (i.toNat+m)).formula n r s (selected T h r i m s) := by
  let U := T.bi ((-i).toNat+m) (i.toNat+m)
  obtain ⟨zero,rep⟩ := (U.layer n r h s).choose_spec
  refine ⟨zero,?_⟩
  intro z
  let v : (restrict (domain p l ((-i).toNat+m)) (skeleton X r)).total :=
    ⟨U.inFamily (1,z.val),by rw [Transport.inputOver,K.apply_one]; exact z.property.2⟩
  let y : Graph (follow K) (codomain q k (i.toNat+m)).proj := ⟨((1,z.val.val.1),(s.map v).val),
    (U.valueOver r s z.val z.property.2).symm⟩
  exact ⟨v,y,⟨(z.val.val.1,U.back.move y),(U.back.proj y).symm⟩,
    ⟨U.localOutput r s z.val z.property.2,(U.localOver r s z.val z.property.2).symm ▸ z.property.1⟩,
    rfl,rfl,rfl,rfl,rep z⟩

def onStrict (m : ℕ) (s : strict p q k l r i m) :=
  value B Q m (selected T h r i m s)

lemma onStrict_track (m : ℕ) {s t : strict p q k l r i m} (ht : Track s t) :
    onStrict B Q T h m s = onStrict B Q T h m t := by
  obtain ⟨S,rfl,rfl,c⟩ := asFamily ht
  let Z := atPt (layerSpace (codomain q k i.toNat) n r)
  let d := (-i).toNat+m
  let D := rebase (inclusion X n) (source p l unitParam)
  let g := fun t => selected T h r i m (S t)
  let f := fun t => level (inclusion X n) B.reduction d (Z := stage Z m)
    (Q.reduction m) (Q.based m) (g t)
  have cg := (T.bi d (i.toNat+m)).layer_continuous n r h S c g
    (fun t => ((T.bi d (i.toNat+m)).layer n r h (S t)).choose_spec)
  let j := induced (input (inclusion X n) (source p l unitParam) d)
  have e : Track (f 0) (f 1) :=
    familyTrack f ((Q.reduction m).continuous.comp (cg.comp
      (continuous_fst.prodMk (j.hom.continuous.comp
        ((B.reduction.e d).symm.continuous.comp continuous_snd)))))
  have eq : Track (renameMap (flatten (FilteredPairing.R D) (-i).toNat m).symm rfl (f 0))
      (renameMap (flatten (FilteredPairing.R D) (-i).toNat m).symm rfl (f 1)) := by
    exact reindexTrack _ e
  unfold onStrict value applyAt
  dsimp only
  rw [show cls (D := stage (FilteredPairing.R D) (-i).toNat) (E := Z) m
      (renameMap (flatten (FilteredPairing.R D) (-i).toNat m).symm rfl (f 0)) =
      cls (D := stage (FilteredPairing.R D) (-i).toNat) (E := Z) m
      (renameMap (flatten (FilteredPairing.R D) (-i).toNat m).symm rfl (f 1))
    from Quot.sound (.track eq)]
where
  reindexTrack {A B C : Sectioned pt.{u}} (e : A = B) {f g : Maps A C}
      (h : Track f g) : Track (renameMap e rfl f) (renameMap e rfl g) := by cases e; exact h

end IndexGeometry.TOP08.CollapseComparison.FiniteLayer

namespace IndexGeometry.TOP08.CollapseComparison.FiniteLayer
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open FibreEvaluation FibreEvaluation.Pinch FibreEvaluation.ReductionMaps
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {O : Operations.{u}}
  {L : Cancellation O} {r i : ℤ} {a : classes (bare p l) (n+k+l)}
  (B : Lift p k l n O a) (Q : Output q k l n O L r i)
  {d₁ d₂ : C(sk X n,X)} {H : (inclusion X n).Homotopy d₁} {K : (inclusion X n).Homotopy d₂}
  [LocallyCompactSpace (sk X n)]
  (T : Transport (source p l unitParam) (bare q k) H K) (h : productSkeleton d₁ d₂ n)

open Encoding Relative FibreSectionModel FibreSectionModel.Layer
variable [LocallyCompactSpace (TopCat.of (skeleton X r))]

def relates (m : ℕ)
    (f : Maps (stage (stage (localObj (source p l unitParam) (stepIncl r)) (-i).toNat) m)
      (stage (codomain q k i.toNat) m))
    (y : (FibreThomTower.diagram O L q l).E (r-n) (i-n)) : Prop :=
  let D := source p l unitParam
  let A := localObj D (stepIncl r)
  let c := (-i).toNat+m
  let E := codomain q k (i.toNat+m)
  ∃ (u : Maps (stage A c) E)
    (e : ∀ w t z, u.map (atWord _ c w (edge D (stepIncl r) (t,z))) = E.sec (D.proj z.val)),
    f = renameMap (flatten A _ _).symm (flatten (bare q k) _ _).symm u ∧
    y = onStrict B Q T h m (readFlat r c u e)

theorem relates_step (m f y) (hf : relates B Q T h m f y) :
    ∃ g, Raises f g ∧ relates B Q T h (m+1) g y := by
  obtain ⟨u,e,rfl,rfl⟩ := hf
  let D := source p l unitParam
  let A := localObj D (stepIncl r)
  let c := (-i).toNat+m
  let E := codomain q k (i.toNat+m)
  let j := FibreStableCone.up u
  have ej (w : Word (c+1)) t z :
      j.map (atWord A (c+1) w (edge D (stepIncl r) (t,z))) = E.suspend.sec (D.proj z.val) :=
    (FibreStableCone.up_lat u w.1 _).trans ((congrArg (fun z => E.latitude (w.1,z)) (e w.2 t z)).trans
      (FibreStableCone.axis E w.1 _))
  refine ⟨_,renameRaise (flatten A (-i).toNat m).symm
    (flatten (bare q k) i.toNat m).symm u,j,ej,rfl,?_⟩
  let s := readFlat r c u e
  let t := readFlat r (c+1) j ej
  refine value_raise B Q T.travels h m ?_ (selectedFormula T h r i m s)
    (selectedFormula T h r i (m+1) t)
  intro b z
  exact (congrArg j.map (congrArg ((onPiece r D).iterate (c+1)).val
    (Transport.outputAt_lat D _ c b z))).trans (FibreStableCone.up_lat u b _)

theorem relates_track (J : Adjunction O) (hp : Fibration p) (hq : Fibration q)
    (m f g x y) (hf : relates B Q T h m f x) (hg : relates B Q T h m g y)
    (t : Track f g) : x = y := by
  obtain ⟨u,e,rfl,rfl⟩ := hf
  obtain ⟨v,a,rfl,rfl⟩ := hg
  apply onStrict_track
  exact strictTrack r _ J (sourceMobile hp l)
    (Mobile.stage (Mobile.stage (coneMobile q hq) k) (i.toNat+m)) e a (unrename _ _ t)
where
  unrename {D E A B : Sectioned X} (a : D = A) (b : E = B) {f g : Maps D E}
      (t : Track (renameMap a b f) (renameMap a b g)) : Track f g := by
    cases a; cases b; exact t

theorem witness (m : ℕ) (s : strict p q k l r i m) (x)
    (e : Encodes p q k l O r i m s x) :
    ∃ f, relates B Q T h m f (onStrict B Q T h m s) ∧
      x = FibreStableCone.post O _ (pathIn O q k i)
        (cls (D := stage (localObj (source p l unitParam) (stepIncl r)) (-i).toNat)
          (E := codomain q k i.toNat) m f) := by
  obtain ⟨u,eval,ed,rfl⟩ := e
  refine ⟨_,⟨u,ed,rfl,?_⟩,rfl⟩
  apply congrArg (onStrict B Q T h m)
  apply FibreStableCone.extMap
  intro z
  let D := source p l unitParam
  let c := (-i).toNat+m
  obtain ⟨w,y,ey⟩ := readVanishing.allWords D c z.val
  have a := (congrArg (stage D c).proj ey).trans (word_over D c w y)
  let v : part D (skeleton X (r+1-1)) :=
    ⟨y,Transport.nested (show r ≤ r+1-1 by omega) (a ▸ z.property)⟩
  obtain ⟨b,hb,h⟩ := eval w v
  have eb : b = z := Subtype.ext (hb.trans ey.symm)
  subst b
  apply Subtype.ext
  exact h.symm.trans (congrArg u.map ((readWord r D c w v
    ((congrArg (stage D c).proj ey) ▸ z.property)).symm.trans
      (congrArg (readPiece r D c).val (Subtype.ext ey.symm))))

omit [LocallyCompactSpace (TopCat.of (skeleton X r))] in
theorem independent (J : Adjunction O) (hp : Fibration p) (hq : Fibration q)
    (m m' : ℕ) (s : strict p q k l r i m) (t : strict p q k l r i m') x
    (e : Encodes p q k l O r i m s x) (e' : Encodes p q k l O r i m' t x) :
    onStrict B Q T h m s = onStrict B Q T h m' t := by
  have : CompactSpace (TopCat.of (skeleton X r)) := compactSkeleton X r
  have : T2Space (TopCat.of (skeleton X r)) := inferInstanceAs (T2Space (skeleton X r))
  obtain ⟨f,hf,ef⟩ := witness B Q T h m s x e
  obtain ⟨g,hg,eg⟩ := witness B Q T h m' t x e'
  exact descendEq (relates B Q T h) (relates_step B Q T h) (relates_track B Q T h J hp hq)
    hf hg ((pathEquiv O hq k i _).injective (ef.symm.trans eg))

end IndexGeometry.TOP08.CollapseComparison.FiniteLayer

namespace IndexGeometry.TOP08.CollapseComparison.FiniteLayer
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open FibreEvaluation FibreEvaluation.Pinch FibreEvaluation.ReductionMaps
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {O : Operations.{u}}
  {L : Cancellation O} {r i : ℤ} {a : classes (bare p l) (n+k+l)}
  (B : Lift p k l n O a) (Q : Output q k l n O L r i)
  {d₁ d₂ : C(sk X n,X)} {H : (inclusion X n).Homotopy d₁} {K : (inclusion X n).Homotopy d₂}
  [LocallyCompactSpace (sk X n)]
  (T : Transport (source p l unitParam) (bare q k) H K) (h : productSkeleton d₁ d₂ n)

variable (J : Adjunction O) (hp : Fibration p) (hq : Fibration q)

def layerMap (x : localGroup O (source p l unitParam) (target q k) r i) :
    (FibreThomTower.diagram O L q l).E (r-n) (i-n) :=
  let e := Encoding.represents J k l r i hp hq x 0
  onStrict B Q T h e.choose e.choose_spec.choose

theorem layerMap_eq (x : localGroup O (source p l unitParam) (target q k) r i)
    (m : ℕ) (s : strict p q k l r i m) (e : Encodes p q k l O r i m s x) :
    layerMap B Q T h J hp hq x = onStrict B Q T h m s :=
  independent B Q T h J hp hq _ m _ s x
    (Encoding.represents J k l r i hp hq x 0).choose_spec.choose_spec.2 e

theorem layerMap_formula (x : localGroup O (source p l unitParam) (target q k) r i)
    (m : ℕ) (s : strict p q k l r i m) (e : Encodes p q k l O r i m s x) :
    ∃ g, (T.travels.run ((-i).toNat+m) (i.toNat+m)).formula n r s g ∧
      LayerValue p q k l n O L B r i Q m g (layerMap B Q T h J hp hq x) := by
  rw [layerMap_eq B Q T h J hp hq x m s e]
  exact ⟨_,selectedFormula T h r i m s,realizes B Q m _⟩

end IndexGeometry.TOP08.CollapseComparison.FiniteLayer

namespace IndexGeometry.TOP08.CollapseComparison.FiniteLayer
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open FibreEvaluation FibreEvaluation.Pinch FibreEvaluation.ReductionMaps
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {O : Operations.{u}}
  {L : Cancellation O} {r i : ℤ} {a : classes (bare p l) (n+k+l)}
  (B : Lift p k l n O a) (Q : Output q k l n O L r i)
  {d₁ d₂ : C(sk X n,X)} {H : (inclusion X n).Homotopy d₁} {K : (inclusion X n).Homotopy d₂}
  [LocallyCompactSpace (sk X n)]
  (T : Transport (source p l unitParam) (bare q k) H K) (h : productSkeleton d₁ d₂ n)
open Encoding Relative FibreSectionModel FibreSectionModel.Layer
open FibreStableCone (axis extLat)
variable [LocallyCompactSpace (TopCat.of (skeleton X r))]

abbrev reducedDomain (p : C(U,X)) (l n : ℕ) :=
  FilteredPairing.R (rebase (inclusion X n) (source p l unitParam))

abbrev reducedTarget (q : C(V,X)) (k n : ℕ) (r i : ℤ) :=
  atPt (layerSpace (codomain q k i.toNat) n r)

def computed (m : ℕ) (s : strict p q k l r i m) :
    Maps (stage (reducedDomain p l n) ((-i).toNat+m)) (stage (reducedTarget q k n r i) m) :=
  level (inclusion X n) B.reduction ((-i).toNat+m) (Z := stage (reducedTarget q k n r i) m)
    (Q.reduction m) (Q.based m) (selected T h r i m s)

lemma computed_congr (m : ℕ) (s s' : strict p q k l r i (m+1)) (t t' : I)
    (e : ∀ z : (restrict (domain p l ((-i).toNat+m)) (skeleton X r)).total,
      (s.map ⟨(domain p l ((-i).toNat+m)).latitude (t,z.val),z.property⟩).val =
      (s'.map ⟨(domain p l ((-i).toNat+m)).latitude (t',z.val),z.property⟩).val)
    (w : (stage (reducedDomain p l n) ((-i).toNat+m)).total) :
    (computed B Q T h (m+1) s).map ((stage (reducedDomain p l n) ((-i).toNat+m)).latitude (t,w)) =
    (computed B Q T h (m+1) s').map ((stage (reducedDomain p l n) ((-i).toNat+m)).latitude (t',w)) := by
  let c := (-i).toNat+m
  let d := i.toNat+m
  let D := source p l unitParam
  let A := rebase (inclusion X n) D
  let R := T.bi (c+1) (d+1)
  induction w using reduced_ind B.reduction c with
  | base =>
    rw [axis,axis]
    exact ((computed B Q T h (m+1) s).based _).trans ((computed B Q T h (m+1) s').based _).symm
  | mk z =>
    refine (congrArg (computed B Q T h (m+1) s).map (B.reduction.lat c t z).symm).trans
      (Eq.trans ?_ (congrArg (computed B Q T h (m+1) s').map (B.reduction.lat c t' z)))
    refine (level_apply (inclusion X n) B.reduction (c+1)
      (Z := stage (reducedTarget q k n r i) (m+1)) (Q.reduction (m+1)) (Q.based (m+1))
      (selected T h r i (m+1) s) ((stage A c).latitude (t,z))).trans (Eq.trans ?_
        (level_apply (inclusion X n) B.reduction (c+1)
          (Z := stage (reducedTarget q k n r i) (m+1)) (Q.reduction (m+1)) (Q.based (m+1))
          (selected T h r i (m+1) s') ((stage A c).latitude (t',z))).symm)
    apply congrArg (Q.reduction (m+1))
    let y := changedInput (inclusion X n) D c z
    have a := (R.layer n r h s).choose_spec
    have b := (R.layer n r h s').choose_spec
    rcases Set.eq_univ_iff_forall.mp (rectangleCover (rebase (inclusion X n) (stage D c))
      d₁ d₂ n r h) y with good|old
    · refine (a.2 ⟨Transport.latInput t y,good⟩).trans
        (Eq.trans ?_ (b.2 ⟨Transport.latInput t' y,good⟩).symm)
      apply congrArg
      apply Subtype.ext
      apply congrArg R.outFamily
      apply Subtype.ext
      refine Prod.ext rfl ?_
      let v : (restrict (stage D c) (skeleton X r)).total :=
        ⟨(T.iterate c).inFamily (1,y),by rw [Transport.inputOver,K.apply_one]; exact good.2⟩
      exact (congrArg (fun z => (s.map z).val)
        (Subtype.ext ((T.iterate c).in_lat 1 t y))).trans ((e v).trans
          (congrArg (fun z => (s'.map z).val) (Subtype.ext ((T.iterate c).in_lat 1 t' y))).symm)
    · exact (a.1 (Transport.latInput t y) old).trans (b.1 (Transport.latInput t' y) old).symm

lemma flatJoin {D E : Sectioned X} {c : ℕ}
    {f g : Maps (stage (localObj D (stepIncl r)) (c+1)) E}
    (a : ∀ w t z, f.map (atWord _ (c+1) w (edge D (stepIncl r) (t,z))) = E.sec (D.proj z.val))
    (b : ∀ w t z, g.map (atWord _ (c+1) w (edge D (stepIncl r) (t,z))) = E.sec (D.proj z.val)) :
    ∀ w t z, (Pinch.join f g).map (atWord _ (c+1) w (edge D (stepIncl r) (t,z))) =
      E.sec (D.proj z.val) := by
  intro w t z
  rw [atWord,join_lat]
  split
  · exact a (_,w.2) t z
  · exact b (_,w.2) t z

lemma read_lat {D E : Sectioned X} (c : ℕ)
    (f : Maps (stage (localObj D (stepIncl r)) (c+1)) E)
    (a : ∀ w t z, f.map (atWord _ (c+1) w (edge D (stepIncl r) (t,z))) = E.sec (D.proj z.val))
    (t : I) (z : (restrict (stage D c) (skeleton X r)).total) :
    ((readFlat r (c+1) f a).map ⟨(stage D c).latitude (t,z.val),z.property⟩).val =
    f.map ((stage (localObj D (stepIncl r)) c).latitude (t,(readPiece r D c).val z)) :=
  congrArg f.map (congrArg ((onPiece r D).iterate (c+1)).val (Transport.outputAt_lat D _ c t z))

lemma computed_join (m : ℕ)
    {f g : Maps (stage (localObj (source p l unitParam) (stepIncl r)) ((-i).toNat+m+1))
      (codomain q k (i.toNat+m+1))}
    (a : ∀ w t z, f.map (atWord _ ((-i).toNat+m+1) w (edge _ (stepIncl r) (t,z))) =
      (codomain q k (i.toNat+m+1)).sec ((source p l unitParam).proj z.val))
    (b : ∀ w t z, g.map (atWord _ ((-i).toNat+m+1) w (edge _ (stepIncl r) (t,z))) =
      (codomain q k (i.toNat+m+1)).sec ((source p l unitParam).proj z.val)) :
    computed B Q T h (m+1) (readFlat r _ (Pinch.join f g) (flatJoin a b)) =
      Pinch.join (computed B Q T h (m+1) (readFlat r _ f a))
        (computed B Q T h (m+1) (readFlat r _ g b)) := by
  apply extLat
  intro t z
  rw [join_lat]
  split
  · refine computed_congr B Q T h m _ _ t _ ?_ z
    intro y
    exact (read_lat ((-i).toNat+m) (Pinch.join f g) (flatJoin a b) t y).trans
      ((join_lat f g t _).trans ((if_pos ‹_›).trans (read_lat ((-i).toNat+m) f a _ y).symm))
  · refine computed_congr B Q T h m _ _ t _ ?_ z
    intro y
    exact (read_lat ((-i).toNat+m) (Pinch.join f g) (flatJoin a b) t y).trans
      ((join_lat f g t _).trans ((if_neg ‹_›).trans (read_lat ((-i).toNat+m) g b _ y).symm))

end IndexGeometry.TOP08.CollapseComparison.FiniteLayer

namespace IndexGeometry.TOP08.CollapseComparison.FiniteLayer
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open FibreEvaluation FibreEvaluation.Pinch FibreEvaluation.ReductionMaps
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
open Towers (ops)
open Composition
attribute [local instance] Pinch.stableGroup

lemma castSource_add {A B Z : Sectioned pt.{u}} (e : A = B) (x y : Stable A Z ∅) :
    castSource e (x+y) = castSource e x + castSource e y := by cases e; rfl

lemma applyAt_join {D Z : Sectioned pt.{u}} (d j m : ℕ) (b : Stable (sphere d) D ∅)
    (f g : Maps (stage D (j+(m+2))) (stage Z (m+2))) :
    applyAt (Z := Z) d j (m+2) b (Pinch.join f g) =
      applyAt (Z := Z) d j (m+2) b f + applyAt (Z := Z) d j (m+2) b g := by
  have e : cls (D := stage D j) (E := Z) (m+2)
      (renameMap (flatten D j (m+2)).symm rfl (Pinch.join f g)) =
      cls (D := stage D j) (E := Z) (m+2) (renameMap (flatten D j (m+2)).symm rfl f) +
      cls (D := stage D j) (E := Z) (m+2) (renameMap (flatten D j (m+2)).symm rfl g) := by
    refine Eq.trans ?_ (Pinch.sum_formula _ _ _ m _ _).symm
    exact congrArg (cls (D := stage D j) (E := Z) (m+2))
      (Shift.relabel_join (flatten D j (m+1)).symm rfl f g)
  unfold applyAt
  rw [e,act_add,castSource_add]

variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} 
  {L : Cancellation ops} {r i : ℤ} {a : classes (bare p l) (n+k+l)}
  (B : Lift p k l n ops a) (Q : Output q k l n ops L r i)
  {d₁ d₂ : C(sk X n,X)} {H : (inclusion X n).Homotopy d₁} {K : (inclusion X n).Homotopy d₂}
  [LocallyCompactSpace (sk X n)]
  (T : Transport (source p l unitParam) (bare q k) H K) (h : productSkeleton d₁ d₂ n)
open Encoding Relative FibreSectionModel FibreSectionModel.Layer
variable [LocallyCompactSpace (TopCat.of (skeleton X r))]

lemma project_onStrict (m : ℕ) (s : strict p q k l r i m) :
    FibreStableCone.post ops (sphere (n+k+l+(-i).toNat)) Q.project
      (Q.shift.middle (onStrict B Q T h m s)) =
    applyAt (Z := reducedTarget q k n r i) (n+k+l) (-i).toNat m B.b (computed B Q T h m s) := by
  unfold onStrict value
  dsimp only
  rw [Q.shift.middle.apply_symm_apply]
  exact Function.surjInv_eq Q.detects.2 _

lemma relates_join (m : ℕ) (f g x y)
    (hf : relates B Q T h (m+2) f x) (hg : relates B Q T h (m+2) g y) :
    relates B Q T h (m+2) (Pinch.join f g) (x+y) := by
  obtain ⟨u,e,rfl,rfl⟩ := hf
  obtain ⟨v,b,rfl,rfl⟩ := hg
  let A := localObj (source p l unitParam) (stepIncl r)
  refine ⟨Pinch.join u v,flatJoin e b,?_,?_⟩
  · exact (Shift.relabel_join (flatten A (-i).toNat (m+1)).symm
      (flatten (bare q k) i.toNat (m+2)).symm u v).symm
  · apply Q.shift.middle.injective
    apply Q.detects.1
    rw [map_add,map_add,project_onStrict,project_onStrict,project_onStrict]
    rw [computed_join B Q T h (m+1) e b]
    exact (applyAt_join (Z := reducedTarget q k n r i) (n+k+l) (-i).toNat m B.b _ _).symm

variable (J : Adjunction ops.{u}) (hp : Fibration p) (hq : Fibration q)
abbrev localD (p : C(U,X)) (l : ℕ) (r i : ℤ) :=
  stage (localObj (source p l unitParam) (stepIncl r)) (-i).toNat

lemma lateRelates (x : localGroup ops (source p l unitParam) (target q k) r i) :
    ∃ N : ℕ, ∀ m ≥ N, ∃ f, relates B Q T h m f (layerMap B Q T h J hp hq x) ∧
      x = pathEquiv ops hq k i (localD p l r i)
        (cls (D := localD p l r i) (E := codomain q k i.toNat) m f) := by
  obtain ⟨N,s,_,e⟩ := represents J k l r i hp hq x 0
  refine ⟨N,?_⟩
  intro m hm
  induction m,hm using Nat.le_induction with
  | base =>
    rw [layerMap_eq B Q T h J hp hq x N s e]
    exact witness B Q T h N s x e
  | succ m _ ih =>
    obtain ⟨f,hf,ex⟩ := ih
    obtain ⟨g,a,hg⟩ := relates_step B Q T h m f _ hf
    exact ⟨g,hg,ex.trans (congrArg (pathEquiv ops hq k i (localD p l r i)) (Quot.sound (.raise a)))⟩

lemma layerMap_add (x y : localGroup ops (source p l unitParam) (target q k) r i) :
    layerMap B Q T h J hp hq (x+y) = layerMap B Q T h J hp hq x + layerMap B Q T h J hp hq y := by
  obtain ⟨m,hm⟩ := lateRelates B Q T h J hp hq x
  obtain ⟨n',hn⟩ := lateRelates B Q T h J hp hq y
  obtain ⟨d,hd⟩ := lateRelates B Q T h J hp hq (x+y)
  let j := m+n'
  obtain ⟨f,hf,ef⟩ := hm (j+2) (by unfold j; omega)
  obtain ⟨g,hg,eg⟩ := hn (j+2) (by unfold j; omega)
  obtain ⟨v,hv,ev⟩ := hd d le_rfl
  refine descendEq (relates B Q T h) (relates_step B Q T h) (relates_track B Q T h J hp hq)
    hv (relates_join B Q T h j _ _ _ _ hf hg) ?_
  apply (pathEquiv ops hq k i (localD p l r i)).injective
  refine ev.symm.trans ?_
  rw [ef,eg]
  refine (map_add (pathEquiv ops hq k i (localD p l r i)) _ _).symm.trans ?_
  exact congrArg (pathEquiv ops hq k i (localD p l r i))
    (Pinch.sum_formula (localD p l r i) (codomain q k i.toNat) ∅ j f g)

def layerHom : localGroup ops (source p l unitParam) (target q k) r i →+
    (FibreThomTower.diagram ops L q l).E (r-n) (i-n) where
  toFun := layerMap B Q T h J hp hq
  map_add' := layerMap_add B Q T h J hp hq
  map_zero' := by
    let F := layerMap B Q T h J hp hq
    exact add_left_cancel (show F 0 + F 0 = F 0 + 0 by
      unfold F; rw [← layerMap_add,add_zero,add_zero])

end IndexGeometry.TOP08.CollapseComparison.FiniteLayer

namespace IndexGeometry.TOP08.CollapseComparison
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open FibreEvaluation FibreEvaluation.Pinch
open FibreEvaluation.Towers (ops)
open TOP05.Couples
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pinch.stableGroup
variable {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
  {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
  {P : Precomposition ops.{u}} {L : Cancellation ops.{u}}
  {a : classes (bare p l) (n+k+l)}
  {S : SectionTower ops P L p q k l unitParam} {T : FibreThomTower.ThomTower ops L q l}
  (A : Presentation (sectionDiagram ops P L (source p l unitParam) (target q k)) S.C S.T)
  (B : Presentation (FibreThomTower.diagram ops L q l) T.couple T.target)
  (C : Comparisons ops P L (source p l unitParam) (target q k))
  (u : Lift p k l n ops a) {d₁ d₂ : C(sk X n,X)}
  {H : (inclusion X n).Homotopy d₁} {K : (inclusion X n).Homotopy d₂}
  [LocallyCompactSpace (sk X n)]
  (h : productSkeleton d₁ d₂ n) (v : Transport (source p l unitParam) (bare q k) H K)
  (Q : ∀ r i, Output q k l n ops L r i)
  (hp : Fibration p) (hq : Fibration q) (ε : ℤ → ℤ → ℤ)

def signedLayer (r i : ℤ) : S.C.E r i →+ (translate T.couple n).E r i := by
  have : CompactSpace (TopCat.of (skeleton X r)) := Encoding.compactSkeleton X r
  have : T2Space (TopCat.of (skeleton X r)) := inferInstanceAs (T2Space (skeleton X r))
  exact ε r i • ((B.e (r-n) (i-n)).symm.toAddMonoidHom.comp
    ((FiniteLayer.layerHom u (Q r i) v h S.J hp hq).comp (rowAt S A C r i).toAddMonoidHom))

theorem signedLayer_formula (he : ∀ r i, ε r i = 1 ∨ ε r i = -1)
    (r i : ℤ) (m : ℕ) (s : strict p q k l r i m) x
    (e : Encodes p q k l ops r i m s (rowAt S A C r i x)) :
    ∃ g, (v.travels.run ((-i).toNat+m) (i.toNat+m)).formula n r s g ∧
      LayerValue p q k l n ops L u r i (Q r i) m g
        (ε r i • B.e (r-n) (i-n) (signedLayer A B C u h v Q hp hq ε r i x)) := by
  let y := FiniteLayer.layerMap u (Q r i) v h S.J hp hq (rowAt S A C r i x)
  let b := B.e (r-n) (i-n)
  have eq : ε r i • b (ε r i • b.symm y) = y := by
    rw [map_zsmul,AddEquiv.apply_symm_apply,smul_smul]
    rcases he r i with e|e <;> rw [e] <;> simp
  have eq2 : ε r i • B.e (r-n) (i-n) (signedLayer A B C u h v Q hp hq ε r i x) = y := eq
  rw [eq2]
  exact FiniteLayer.layerMap_formula u (Q r i) v h S.J hp hq _ m s e

/-- The entire E-column and the prescribed total homomorphism are fixed here.
The remaining data are the D-column and its four compatibility equations. -/
theorem assemble (he : ∀ r i, ε r i = 1 ∨ ε r i = -1)
    (f : ∀ r i, S.C.D r i →+ (translate T.couple n).D r i)
    (s : S.T.A 0 ≃+ Stable (bare p l) (bare q k) ∅)
    (t : T.target.A (0-n) ≃+ classes (bare q k) (n+k+l))
    (ci : ∀ r i x, f r i (TOP05.Couples.i S.C r i x) =
      TOP05.Couples.i (translate T.couple n) r i (f (r+1) i x))
    (cj : ∀ r i x, signedLayer A B C u h v Q hp hq ε r i (TOP05.Couples.j S.C r i x) =
      TOP05.Couples.j (translate T.couple n) r i (f r i x))
    (ck : ∀ r i x, f (r+1) (i+1) (TOP05.Couples.k S.C r i x) =
      TOP05.Couples.k (translate T.couple n) r i (signedLayer A B C u h v Q hp hq ε r i x))
    (square : ∀ r x, evaluate (bare p l) (bare q k) (n+k+l) a (s (S.T.f r 0 x)) =
       t (T.target.f (r-n) (0-n) (f r 0 x))) :
    Nonempty (Geometric p q k l n a) := by
  let M : TOP05.Couples.Comparison S.C (translate T.couple n) :=
    ⟨f,signedLayer A B C u h v Q hp hq ε,ci,cj,ck⟩
  obtain ⟨model⟩ := modelOfFormula hp hq M A B C u h v.travels Q ε he
    (signedLayer_formula A B C u h v Q hp hq ε he)
  exact ⟨⟨ops,P,L,S,T,M,s,t,evaluate _ _ _ a,evaluate_formula _ _ _ a,square,model⟩⟩


/-- Package the column while retaining its dependence on the chosen
transport, skeletal representative and routes. -/
def layerDataOf (hp : Fibration p) (hq : Fibration q)
    (A : Presentation (sectionDiagram ops P L (source p l unitParam) (target q k)) S.C S.T)
    (B : Presentation (FibreThomTower.diagram ops L q l) T.couple T.target)
    (C : Comparisons ops P L (source p l unitParam) (target q k))
    (u : Lift p k l n ops a) (h : productSkeleton d₁ d₂ n)
    (v : Transport (source p l unitParam) (bare q k) H K)
    (Q : ∀ r i, Output q k l n ops L r i) :
    LayerData p q k l n a := by
  choose ins split single using fun b d => diskConversion ops P L q l T B hq b d
  let g := signedLayer A B C u h v Q hp hq (fun _ _ => 1)
  have formula : ∀ r i m (s : strict p q k l r i m) x,
      Encodes p q k l ops r i m s (rowAt S A C r i x) →
      ∃ φ, (v.travels.run ((-i).toNat+m) (i.toNat+m)).formula n r s φ ∧
        LayerValue p q k l n ops L u r i (Q r i) m φ (B.e (r-n) (i-n) (g r i x)) := by
    intro r i m s x hx
    obtain ⟨φ,hφ,e⟩ := signedLayer_formula A B C u h v Q hp hq (fun _ _ => 1)
      (fun _ _ => Or.inl rfl) r i m s x hx
    rw [one_smul] at e
    exact ⟨φ,hφ,e⟩
  refine ⟨ops,P,L,S,T,A,B,C,sectionDisks S A C hp hq,fun _ _ _ => rfl,ins,split,single,
    u,d₁,d₂,H,K,h,v.travels,Q,g,?_,?_,?_,formula,?_⟩
  · intro r i x N
    exact Encoding.represents S.J k l r i hp hq (rowAt S A C r i x) N
  · intro r i m s
    let e := rowAt S A C r i
    obtain ⟨y,hy,uniq⟩ := Encoding.encode p q k l ops r i m s
    refine ⟨e.symm y,?_,fun z hz => e.injective ((uniq (e z) hz).trans (e.apply_symm_apply y).symm)⟩
    change Encodes _ _ _ _ _ _ _ _ _ (e (e.symm y))
    rwa [e.apply_symm_apply]
  · intro r i m s x hx
    have : CompactSpace (TopCat.of (skeleton X r)) := Encoding.compactSkeleton X r
    have : T2Space (TopCat.of (skeleton X r)) := inferInstanceAs (T2Space (skeleton X r))
    exact ⟨Encoding.raised r s, Encoding.encode_raise p q k l ops r i m s _ hx,
      fun t z => ⟨_,rfl,Encoding.raised_lat r s t z⟩⟩
  · intro ε he r i m s x hx
    obtain ⟨φ,hφ,e⟩ := formula r i m s x hx
    refine ⟨φ,hφ,?_⟩
    rw [AddMonoidHom.smul_apply,map_zsmul,smul_smul]
    have eq : ε r i * ε r i = 1 := by
      rcases he r i with j|j <;> rw [j] <;> simp
    rwa [eq,one_smul]

open FibreEvaluation.Puppe (action)
open FibreEvaluation.Shift (cancel)

/-- Fix the actual towers and the local comparisons once for the whole
family of bidegrees. The transport and the lift are shared by all columns. -/
def concreteLayers [Nonempty X] (p : C(U,X)) (q : C(V,X)) (k l n : ℕ)
    (hp : Spherical p k) (hq : Spherical q l) (op : Orientation p k)
    (a : classes (bare p l) (n+k+l)) : LayerData p q k l n a := by
  have : CompactSpace (sk X n) := Encoding.compactSkeleton X n
  have : T2Space (sk X n) := inferInstanceAs (T2Space (skeleton X n))
  let S := FibreEvaluation.sections p q k l unitParam
  let T := FibreEvaluation.thom q l
  let C := CellPages.SectionIncidence.comparisons ops action cancel (source p l unitParam) (target q k)
  let diag := skeletalDiagonal X n
  let H := diag.choose_spec.choose_spec.2.1.some
  let K := diag.choose_spec.choose_spec.2.2.some
  let v := (Transport.exists_of_mobile (sourceMobile hp.1 l)
    (Mobile.stage (coneMobile q hq.1) k) H K).some
  let Q := fun r i => (QuotientCone.output q ops cancel hq.1 FibreEvaluation.coneLaws k l n r i).some
  exact layerDataOf (S := S) (T := T) hp.1 hq.1 (present S.presents) (present T.presents)
    C (Support.lift p k l n hp op a).some diag.choose_spec.choose_spec.1 v Q

theorem layers : layerExistence.{u} := by
  intro X U V cw conn n z hz p q k l hp hq op _ a
  letI : Finite (Σ j, Cell X j) := hz.1
  exact ⟨concreteLayers p q k l n hp hq op a⟩

end IndexGeometry.TOP08.CollapseComparison
