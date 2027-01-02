import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.Normalize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.StableReduction
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftSphereModels
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial unitInterval
namespace IndexGeometry.TOP08.Difference
open Ordered Stable FamilyExtension SSet.modelCategoryQuillen HomotopicalAlgebra
set_option backward.isDefEq.respectTransparency false
variable {X V : Base}
namespace Comparison
open Extension FamilyExtension.Diagram
open private preOver from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension
variable {r : Rank} {E : Base} {π : E ⟶ Ordered.BG r}
  {J : V ⟶ Ordered.BG r} {z : X ⟶ Ordered.BG r}

def diagram (a : Reduction π J z) : Diagram π X :=
  ofHom a.comparison a.good.choose

def Concordant (a b : Reduction π J z) : Prop :=
  ∃ (v : X ⊗ Δ[1] ⟶ V) (D : Diagram π (X ⊗ Δ[1])),
    ι₀ ≫ v = a.vector ∧ ι₁ ≫ v = b.vector ∧
    D.src = v ≫ J ∧ D.dst = fst _ _ ≫ z ∧
    D.res ι₀ = diagram a ∧ D.res ι₁ = diagram b

def Records (l : Lift J z) (a : Reduction π J z) : Prop :=
  l.vector = a.vector ∧ ∃ (t : Comp π l.path) (ht : Transport (track l) t),
    (pack (track l) t ht).res ι₀ = diagram a

lemma represented (hπ : Universal π) (a : Reduction π J z) : ∃ l, Records l a := by
  obtain ⟨P,t,ht,e⟩ := (paths _ _ π hπ _ _ _ a.comparison a.good).1
  refine ⟨⟨a.vector,P.map,P.start,P.finish⟩,rfl,t,ht,?_⟩
  apply (pack_bottom ht).trans
  unfold diagram
  generalize_proofs
  congr 1

lemma recorded (hπ : Universal π) (l : Lift J z) : ∃ a, Records l (π := π) a := by
  obtain ⟨t,ht⟩ := (transports _ _ π hπ _ _ _ (track l)).1
  exact ⟨⟨l.vector,bottom (track l) t,comparisonBottom _ ht⟩,rfl,t,ht,pack_bottom ht⟩

lemma goodCylinder (D : Diagram π (X ⊗ Δ[1])) (h : (D.res ι₀).Good)
    (k : (D.res ι₁).Good) : D.Good := by
  rw [good_iff] at *
  intro a
  let v := a ≫ fst _ _
  have : a = v ≫ ι₀ ∨ a = v ≫ ι₁ := by
    let x := stdSimplex.asOrderHom (yonedaEquiv a).2 0
    have e : x = 0 ∨ x = 1 := (show ∀ y : Fin 2, y = 0 ∨ y = 1 by decide) x
    rcases e with e|e
    · left
      apply SSet.yonedaEquiv.injective
      apply Prod.ext
      · rfl
      apply SSet.stdSimplex.ext
      intro i
      have : i = 0 := (show ∀ i : Fin 1, i = 0 by decide) i
      subst i
      exact e
    · right
      apply SSet.yonedaEquiv.injective
      apply Prod.ext
      · rfl
      apply SSet.stdSimplex.ext
      intro i
      have : i = 0 := (show ∀ i : Fin 1, i = 0 by decide) i
      subst i
      exact e
  rcases this with e|e
  · rw [e]; exact h v
  · rw [e]; exact k v

lemma uniqueDiagram (hπ : Universal π) {l : Lift J z} {a b : Reduction π J z}
    (ha : Records l a) (hb : Records l b) : Concordant a b := by
  obtain ⟨ea,t,ht,ta⟩ := ha
  obtain ⟨eb,d,hd,db⟩ := hb
  let P := track l
  let u := (⊥ : X.Subcomplex).ι
  have hr : Rel (bottom P t) (bottom P d) z (incl π u rfl) := by
    obtain ⟨L,h,k,w,_⟩ := transportsUnique hπ.1 P t d ht hd
    have hh : OverHomotopy (pullback.fst P.map π ≫ fst _ _ ≫ z) π t d := ⟨L,h,k,w⟩
    have hh' := preOver hh (incl π ι₀ P.start)
    rw [incl,pullback.lift_fst_assoc,Category.assoc,← Category.assoc ι₀,ι₀_fst,Category.id_comp] at hh'
    obtain ⟨H,h₀,h₁,hp⟩ := hh'
    refine ⟨H,h₀,h₁,hp,?_⟩
    apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro x
    exact False.elim (((pullback.fst (u ≫ l.vector ≫ J) π).app i x.1).property)
  obtain ⟨D,sf,sg,m,n,_⟩ := fromRel (comparisonBottom P ht) (comparisonBottom P hd) hr
  exact ⟨fst _ _ ≫ l.vector,D,by simp [ea],by simp [eb],sf.trans (Category.assoc _ _ _).symm,
    sg,m.trans ((pack_bottom ht).symm.trans ta),n.trans ((pack_bottom hd).symm.trans db)⟩

private def transposePrism (X : Base) : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ (X ⊗ Δ[1]) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

lemma uniquePath (hπ : Universal π) {l m : Lift J z} {a : Reduction π J z}
    (hl : Records l a) (hm : Records m a) : Connects l m := by
  obtain ⟨v,P,p,q⟩ := l
  obtain ⟨w,Q,s,d⟩ := m
  obtain ⟨e,t,ht,ta⟩ := hl
  obtain ⟨e',b,hb,ba⟩ := hm
  change v = a.vector at e
  change w = a.vector at e'
  subst w v
  let L : Track (a.vector ≫ J) z := ⟨P,p,q⟩
  let M : Track (a.vector ≫ J) z := ⟨Q,s,d⟩
  let u := (⊥ : X.Subcomplex).ι
  have hs : (pack L t ht).res (u ▷ Δ[1]) = (pack M b hb).res (u ▷ Δ[1]) :=
    Diagram.ext fun _ x => False.elim x.1.property
  have eq : bottom L t = bottom M b := by
    have hh := ((pack_bottom ht).symm.trans ta).trans (ba.symm.trans (pack_bottom hb))
    have h := congrArg (fun D : Diagram π X => HEq D.hom (bottom M b)) hh
    apply eq_of_heq
    rw [← ofHom_hom (bottom L t) (comparisonBottom L ht).choose]
    exact h.mpr (heq_of_eq (ofHom_hom _ _))
  have hr : Rel (bottom L t) (bottom M b) z (incl π u rfl) := by
    rw [← eq]
    refine ⟨fst _ _ ≫ bottom L t,by simp,by simp,?_,?_⟩
    · rw [Category.assoc,(comparisonBottom L ht).choose]
    · rw [whiskerRight_fst_assoc]
  obtain ⟨H,h₀,h₁,hp,hq,_⟩ := squareOfRel hπ ht hb hs hr
  refine ⟨⟨fst _ _ ≫ a.vector,transposePrism X ≫ H,?_,?_⟩,by simp,by simp,h₀,h₁⟩
  · rw [Category.assoc]; exact hp
  · exact hq

lemma face (hπ : Universal π) {l : Lift J (fst X Δ[1] ≫ z)}
    {a : Reduction π J (fst X Δ[1] ≫ z)} (h : Records l a)
    (u : X ⟶ X ⊗ Δ[1]) (hu : u ≫ fst _ _ = 𝟙 _)
    {m : Lift J z} {b : Reduction π J z}
    (hv : u ≫ l.vector = m.vector) (hp : u ▷ Δ[1] ≫ l.path = m.path)
    (he : u ≫ a.vector = b.vector) (hd : (diagram a).res u = diagram b) : Records m b := by
  obtain ⟨e,t,ht,ha⟩ := h
  let D := (pack (track l) t ht).res (u ▷ Δ[1])
  have ds : D.src = m.path := hp
  have dt : D.dst = fst _ _ ≫ z := by
    change u ▷ Δ[1] ≫ fst _ _ ≫ fst _ _ ≫ z = _
    rw [whiskerRight_fst_assoc,← Category.assoc u,hu,Category.id_comp]
  have top : D.res ι₁ = identity π z := by
    unfold D
    rw [res_res,ι₁_comp,← res_res,pack_top,identity_res,← Category.assoc,hu,Category.id_comp]
  have bot : D.res ι₀ = diagram b := by
    unfold D
    rw [res_res,ι₀_comp,← res_res,ha,hd]
  have ev : m.vector = b.vector := by rw [← hv,e,he]
  have aux (p : X ⊗ Δ[1] ⟶ Ordered.BG r) (ep : D.src = p)
      (h₁ : ι₁ ≫ p = z) (h₀ : ι₀ ≫ p = m.vector ≫ J) :
      ∃ (w : Comp π p) (hw : Transport (Track.mk p h₀ h₁) w),
        pack (Track.mk p h₀ h₁) w hw = D := by
    subst p
    have hw : Transport (Track.mk D.src h₀ h₁) D.hom :=
      transportOfTop hπ.1 _ _ (by rw [D.over,dt])
        ((res_eq D ι₁ h₁ (congrArg dst top) _ pullback.condition.symm).mp top)
    refine ⟨D.hom,hw,?_⟩
    have aux' (g : X ⊗ Δ[1] ⟶ Ordered.BG r) (eg : D.dst = g)
        (w : D.hom ≫ π = pullback.fst D.src π ≫ g) : ofHom D.hom w = D := by
      subst g; exact eq_ofHom D
    exact aux' _ dt hw.1.choose
  obtain ⟨w,hw,ew⟩ := aux _ ds m.finish m.start
  exact ⟨ev,w,hw,(congrArg (fun F => F.res ι₀) ew).trans bot⟩

lemma diagramCylinder {a b : Reduction π J z} (h : Concordant a b) :
    ∃ d : Reduction π J (fst X Δ[1] ≫ z), ι₀ ≫ d.vector = a.vector ∧
      ι₁ ≫ d.vector = b.vector ∧ (diagram d).res ι₀ = diagram a ∧
        (diagram d).res ι₁ = diagram b := by
  obtain ⟨v,D,h₀,h₁,s,t,m,n⟩ := h
  have good := goodCylinder D (m.symm ▸ (show (diagram a).Good from good_ofHom a.good))
    (n.symm ▸ (show (diagram b).Good from good_ofHom b.good))
  have aux (f g : X ⊗ Δ[1] ⟶ Ordered.BG r) (e : D.src = f) (k : D.dst = g) :
      ∃ (w : Comp π f) (hw : IsComparison w g), ofHom w hw.choose = D := by
    subst f g
    exact ⟨D.hom,good,eq_ofHom D⟩
  obtain ⟨w,hw,e⟩ := aux _ _ s t
  exact ⟨⟨v,w,hw⟩,h₀,h₁,(congrArg (fun F => F.res ι₀) e).trans m,
    (congrArg (fun F => F.res ι₁) e).trans n⟩

def endLift (l : Lift J (fst X Δ[1] ≫ z)) (u : X ⟶ X ⊗ Δ[1])
    (hu : u ≫ fst _ _ = 𝟙 _) : Lift J z where
  vector := u ≫ l.vector
  path := u ▷ Δ[1] ≫ l.path
  start := by rw [← Category.assoc,ι₀_comp,Category.assoc,l.start,Category.assoc]
  finish := by rw [← Category.assoc,ι₁_comp,Category.assoc,l.finish,← Category.assoc,hu,Category.id_comp]

lemma endReduction (a : Reduction π J (fst X Δ[1] ≫ z)) (u : X ⟶ X ⊗ Δ[1])
    (hu : u ≫ fst _ _ = 𝟙 _) : ∃ b : Reduction π J z,
      u ≫ a.vector = b.vector ∧ (diagram a).res u = diagram b := by
  have h : u ≫ fst _ _ ≫ z = z := by rw [← Category.assoc,hu,Category.id_comp]
  have g := comparisonIncl a.good u (Category.assoc _ _ _).symm h
  exact ⟨⟨u ≫ a.vector,_,g⟩,rfl,ofHom_res (Category.assoc _ _ _).symm h rfl⟩

lemma compatible (hπ : Universal π) {l m : Lift J z} {a b : Reduction π J z}
    (hl : Records l a) (hm : Records m b) (h : Connects l m) :
    Quot.mk Concordant a = Quot.mk Concordant b := by
  obtain ⟨d,h₀,h₁,p,q⟩ := h
  obtain ⟨c,hc⟩ := recorded hπ d
  obtain ⟨x,xv,xd⟩ := endReduction c ι₀ (ι₀_fst _)
  obtain ⟨y,yv,yd⟩ := endReduction c ι₁ (ι₁_fst _)
  have hx := face hπ hc ι₀ (ι₀_fst _) h₀ p xv xd
  have hy := face hπ hc ι₁ (ι₁_fst _) h₁ q yv yd
  have xy : Concordant x y := ⟨c.vector,diagram c,xv,yv,rfl,rfl,xd,yd⟩
  exact (Quot.sound (uniqueDiagram hπ hl hx)).trans
    ((Quot.sound xy).trans (Quot.sound (uniqueDiagram hπ hy hm)))

lemma compatibleInv (hπ : Universal π) {l m : Lift J z} {a b : Reduction π J z}
    (hl : Records l a) (hm : Records m b) (h : Concordant a b) :
    Quot.mk Connects l = Quot.mk Connects m := by
  obtain ⟨c,h₀,h₁,p,q⟩ := diagramCylinder h
  obtain ⟨d,hd⟩ := represented hπ c
  let x := endLift d ι₀ (ι₀_fst _)
  let y := endLift d ι₁ (ι₁_fst _)
  have hx : Records x a := face hπ hd ι₀ (ι₀_fst _) rfl rfl h₀ p
  have hy : Records y b := face hπ hd ι₁ (ι₁_fst _) rfl rfl h₁ q
  have xy : Connects x y := ⟨d,rfl,rfl,rfl,rfl⟩
  exact (Quot.sound (uniquePath hπ hl hx)).trans
    ((Quot.sound xy).trans (Quot.sound (uniquePath hπ hy hm)))

theorem classes (hπ : Universal π) (J : V ⟶ Ordered.BG r) (z : X ⟶ Ordered.BG r) :
    ∃ e : LClasses J z ≃ Quot (Concordant (π := π) (J := J) (z := z)),
      ∀ l a, Records l a → e (Quot.mk _ l) = Quot.mk _ a := by
  choose f hf using fun l : Lift J z => recorded hπ l
  choose g hg using fun a : Reduction π J z => represented hπ a
  refine ⟨⟨Quot.lift (fun l => Quot.mk _ (f l)) (fun l m h => compatible hπ (hf l) (hf m) h),
    Quot.lift (fun a => Quot.mk _ (g a)) (fun a b h => compatibleInv hπ (hg a) (hg b) h),
    ?_,?_⟩,?_⟩
  · intro q
    induction q using Quot.inductionOn with
    | h l => exact Quot.sound (uniquePath hπ (hg (f l)) (hf l))
  · intro q
    induction q using Quot.inductionOn with
    | h a => exact Quot.sound (uniqueDiagram hπ (hf (g a)) (hg a))
  · intro l a h
    exact Quot.sound (uniqueDiagram hπ (hf l) h)


lemma face_iff {A : Base} {f : A ⟶ Ordered.BG r} {g : A ⟶ Ordered.BG r}
    {y : X ⟶ Ordered.BG r} {s : Comp π f} {t : Comp π y}
    {u : X ⟶ A} {w : s ≫ π = pullback.fst f π ≫ g} {d : t ≫ π = pullback.fst y π ≫ z}
    (h : u ≫ f = y) (k : u ≫ g = z) :
    (ofHom s w).res u = ofHom t d ↔ incl π u h ≫ s = t := by
  refine ⟨fun e => ?_, ofHom_res h k⟩
  have a := (res_eq (ofHom s w) u h k t d).mp e
  rwa [ofHom_hom] at a

lemma records_iff (l : Lift J z) (a : Reduction π J z) : Records l a ↔ Matches l a := by
  constructor
  · rintro ⟨h,t,ht,e⟩
    exact ⟨h,t,ht,(face_iff (s := t) (t := a.comparison) (w := ht.1.choose)
      (d := a.good.choose) (u := ι₀) (by rw [← h]; exact l.start) (by simp)).mp e⟩
  · rintro ⟨h,t,ht,e⟩
    exact ⟨h,t,ht,ofHom_res (by rw [← h]; exact l.start) (by simp) e⟩

lemma concordant_iff (a b : Reduction π J z) : Concordant a b ↔ CylinderRel a b := by
  constructor
  · intro h
    obtain ⟨d,p,q,s,t⟩ := diagramCylinder h
    refine ⟨d,p,q,?_,?_⟩
    · exact (face_iff (s := d.comparison) (t := a.comparison) (w := d.good.choose)
        (d := a.good.choose) (u := ι₀) (by rw [← Category.assoc,p]) (by simp)).mp s
    · exact (face_iff (s := d.comparison) (t := b.comparison) (w := d.good.choose)
        (d := b.good.choose) (u := ι₁) (by rw [← Category.assoc,q]) (by simp)).mp t
  · rintro ⟨d,p,q,s,t⟩
    exact ⟨d.vector,diagram d,p,q,rfl,rfl,
      ofHom_res (by rw [← Category.assoc,p]) (by simp) s,
      ofHom_res (by rw [← Category.assoc,q]) (by simp) t⟩

theorem classesSpecProof : ClassesSpec := by
  intro X V E r π hπ J z
  have h : @CylinderRel X V r E π J z = Concordant :=
    funext fun a => funext fun b => propext (concordant_iff a b).symm
  rw [h]
  obtain ⟨e,he⟩ := classes hπ J z
  exact ⟨e,fun l a h => he l a ((records_iff l a).mpr h)⟩

end Comparison

end IndexGeometry.TOP08.Difference

namespace IndexGeometry.TOP08.Difference.Whitney
open JointTopology.Bundles JointTopology.Bundles.Grass Frames Grass.Charts Grass.Schubert
open scoped InnerProductSpace unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {r N : ℕ}
lemma weave_even (a b : Seq) (i : ℕ) : weave (a,b) (2*i) = a i := by
  change (if _ then _ else _) = _
  rw [ite_eq_left (by omega),show 2*i/2 = i by omega]

lemma weave_odd (a b : Seq) (i : ℕ) : weave (a,b) (2*i+1) = b i := by
  change (if _ then _ else _) = _
  rw [ite_eq_right (by omega),show (2*i+1)/2 = i by omega]

lemma seq_ext {a b : Seq} (e : ∀ i, a (2*i) = b (2*i)) (o : ∀ i, a (2*i+1) = b (2*i+1)) :
    a = b := by
  funext i
  by_cases h : i % 2 = 0
  · convert e (i/2) using 2 <;> omega
  · convert o (i/2) using 2 <;> omega

lemma weave_cont : Continuous weave := by
  apply continuous_pi
  intro i
  by_cases h : i % 2 = 0
  · exact ((continuous_apply (i/2)).comp continuous_fst).congr fun x => (ite_eq_left h).symm
  · exact ((continuous_apply (i/2)).comp continuous_snd).congr fun x => (ite_eq_right h).symm

lemma splitEven (w : Pl r N) (v : Std ℝ N) (i : ℕ) :
    splitMap w v (2*i) = pad N ((sub w).starProjection (eu v)) i := weave_even _ _ _

lemma splitOdd (w : Pl r N) (v : Std ℝ N) (i : ℕ) :
    splitMap w v (2*i+1) = pad N ((sub w)ᗮ.starProjection (eu v)) i := weave_odd _ _ _

lemma splitInj (w : Pl r N) : Function.Injective (splitMap w) := by
  intro a b e
  have l := pad_inj ℝ N (show pad N ((sub w).starProjection (eu a)) =
      pad N ((sub w).starProjection (eu b)) by
    funext i; rw [← splitEven,← splitEven,e])
  have m := pad_inj ℝ N (show pad N ((sub w)ᗮ.starProjection (eu a)) =
      pad N ((sub w)ᗮ.starProjection (eu b)) by
    funext i; rw [← splitOdd,← splitOdd,e])
  apply eu.injective
  simpa only [Submodule.starProjection_add_starProjection_orthogonal] using congrArg₂ (· + ·) l m

lemma splitRange (w : Pl r N) (z : Seq) :
    z ∈ LinearMap.range (splitMap w) ↔
      (fun i => z (2*i)) ∈ w.space ∧ (fun i => z (2*i+1)) ∈ (sub w)ᗮ.map (pad N) := by
  have hw : (sub w).map (pad N) = w.space := section_map (finite_supported w)
  rw [← hw]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨⟨_,(sub w).starProjection_apply_mem (eu v),(funext (splitEven w v)).symm⟩,
      ⟨_,(sub w)ᗮ.starProjection_apply_mem (eu v),(funext (splitOdd w v)).symm⟩⟩
  · rintro ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
    have e : (sub w).starProjection (a+b) = a :=
      Submodule.eq_starProjection_of_mem_orthogonal' ha hb rfl
    refine ⟨eu.symm (a+b),seq_ext (fun i => ?_) (fun i => ?_)⟩
    · rw [splitEven,eu.apply_symm_apply,e,ea]
    · rw [splitOdd,eu.apply_symm_apply,Submodule.starProjection_orthogonal_val,e,add_sub_cancel_left,eb]

lemma projContinuous : Continuous (fun z : Pl r N × Euc ℝ N =>
    (sub z.1).starProjection z.2) := by
  have ex (v : Euc ℝ N) : v = ∑ i : Fin N, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  have e (z : Pl r N × Euc ℝ N) :
      (sub z.1).starProjection z.2 = ∑ i, z.2 i • projAxes z.1 i := by
    conv => lhs; rw [ex z.2]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  simp_rw [e]
  exact continuous_finsetSum _ fun i _ =>
    ((PiLp.continuous_apply 2 _ i).comp continuous_snd).smul
      ((continuous_apply i).comp ((axes_embedding ℝ r N).continuous.comp continuous_fst))

lemma splitContinuous : Continuous (fun z : Pl r N × Std ℝ N => splitMap z.1 z.2) := by
  have h := projContinuous (r := r) (N := N)
  have k : Continuous (fun z : Pl r N × Euc ℝ N => (sub z.1)ᗮ.starProjection z.2) := by
    simp_rw [Submodule.starProjection_orthogonal_val]
    exact continuous_snd.sub h
  have c := (pad (K := ℝ) N).continuous_of_finiteDimensional
  have a : Continuous (fun z : Pl r N × Std ℝ N => (z.1, eu z.2)) :=
    continuous_fst.prodMk (eu.continuous.comp continuous_snd)
  have b := (c.comp (h.comp a)).prodMk (c.comp (k.comp a))
  apply (weave_cont.comp b).congr
  intro z
  rfl

open JointTopology VectorSpec

noncomputable def family (f : Pl r N → Std ℝ N →ₗ[ℝ] Seq)
    (hi : ∀ w, Function.Injective (f w))
    (hc : Continuous (fun z : Pl r N × Std ℝ N => f z.1 z.2))
    (M : ℕ) (hs : ∀ w x, f w x ∈ flag ℝ M) :
    Family (VBundle.trivial ℝ (Pl r N) N) Unit where
  j _ w := f w
  valid := ⟨(hc.comp ((Bundle.Trivial.homeomorphProd (Pl r N) (Std ℝ N)).continuous.comp
    continuous_snd)).continuousOn,fun _ w _ => hi w, M, fun _ w _ x => hs w x⟩

lemma splitBound (w : Pl r N) (v : Std ℝ N) : splitMap w v ∈ flag ℝ (2*N) := by
  intro i hi
  change (if i % 2 = 0 then pad N ((sub w).starProjection (eu v)) (i/2)
    else pad N ((sub w)ᗮ.starProjection (eu v)) (i/2)) = 0
  split <;> exact pad_mem _ _ (by omega)

/-- A continuously varying orthogonal complement together with a path
from any fixed frame to the interlaced image of the splitting. -/
lemma splitHomotopy {d : ℕ} (h : N - r = d) (a : Plane ℝ N ⊤) :
    ∃ (b : C(Pl r N, Plane ℝ d ⊤)) (H : C(I × Pl r N, Plane ℝ N ⊤)),
      (∀ w, (b w).space = (sub w)ᗮ.map (pad N)) ∧
      (∀ w, H (0,w) = a) ∧ ∀ w, (H (1,w)).space = LinearMap.range (splitMap w) := by
  subst d
  let f : C(Pl r N,Plane ℝ r ⊤) := ⟨extendPlane le_top,(embedding_plane ℝ r N).continuous⟩
  obtain ⟨b,hb⟩ := complement_family f (N := N) (fun w => finite_supported w)
  have := compact_planes ℝ r N
  have := (axes_embedding ℝ r N).t2Space
  obtain ⟨p,hp⟩ := a.represented
  obtain ⟨M,_,hM,_⟩ := p.orth
  let A := family (r := r) (fun _ => p.eval) (fun _ => p.inj)
    (p.eval.continuous_of_finiteDimensional.comp continuous_snd) M (fun _ => hM)
  let B := family (r := r) splitMap splitInj splitContinuous (2*N) splitBound
  obtain ⟨c,F,hF,h₀,h₁,_⟩ := VectorPaths.realization _ ∅ isClosed_empty A B
    (fun _ e => False.elim e)
  have hr : (VBundle.trivial ℝ (Pl r N) N).rank = N := by
    change Module.finrank ℝ (Fin N → ℝ) = N
    simp
  have aux (k : ℕ) (G : C(I × Pl r N, Plane ℝ k ⊤)) (hk : k = N) :
      ∃ H : C(I × Pl r N, Plane ℝ N ⊤), ∀ x, (H x).space = (G x).space := by
    subst k; exact ⟨G,fun _ => rfl⟩
  obtain ⟨H,hH⟩ := aux _ F hr
  refine ⟨⟨_,(embedding_plane ℝ _ _).continuous.comp b.continuous⟩,H,hb,?_,?_⟩
  · intro w
    apply VectorPaths.planeEq
    rw [hH,← hF 0 w,h₀]
    exact hp
  · intro w
    rw [hH,← hF 1 w,h₁]; rfl

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
open Ordered Stable Stable.Suspension
variable {X : Base} {U : RealTower} {m n : ℕ}

lemma homotopyOfFamily (F : C(I × ↥|X|,Plane ℝ (n+3) ⊤))
    (v : X ⟶ (vectorStages U).obj n)
    (h : ∀ x, (adj (X := PlaneSpace n) v x).down = F (0,x)) :
    ∃ w : X ⟶ (vectorStages U).obj n,
      Nonempty (SSet.Homotopy (v ≫ stageMap U n) (w ≫ stageMap U n)) ∧
      ∀ x, (adj (X := PlaneSpace n) w x).down = F (1,x) := by
  let p : |(X ⊗ Δ[1])| ⟶ PlaneSpace n := TopCat.ofHom
    ⟨fun y => ULift.up (F ((prism X y).2,(prism X y).1)),
      continuous_uliftUp.comp (F.continuous.comp
        ((prism X).continuous.snd.prodMk (prism X).continuous.fst))⟩
  let H := sSetTopAdj.homEquiv _ _ p
  have e : adj H = p := (sSetTopAdj.homEquiv _ _).symm_apply_apply _
  have he : ι₀ ≫ H = v := by
    apply adj_inj (X := PlaneSpace n)
    rw [pre,e]
    apply ConcreteCategory.hom_ext
    intro x
    apply ULift.ext
    change F ((prism X (SSet.toTop.map ι₀ x)).2,(prism X (SSet.toTop.map ι₀ x)).1) = _
    rw [prism_lo]
    exact (h x).symm
  refine ⟨ι₁ ≫ H,⟨⟨H ≫ stageMap U n,?_,?_,?_⟩⟩,?_⟩
  · rw [← Category.assoc,he]; rfl
  · exact (Category.assoc _ _ _).symm
  · apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro x
    exact False.elim x.1.property
  · intro x
    rw [pre,e]
    change F ((prism X (SSet.toTop.map ι₁ x)).2,(prism X (SSet.toTop.map ι₁ x)).1) = _
    rw [prism_hi]

lemma finiteSupport [X.Finite] (v : X ⟶ (vectorStages U).obj m) :
    ∃ L : ℕ, ∀ N ≥ L, ∃ w : C(↥|X|, Pl (m+3) N),
      ∀ x, (w x).space = spaceAt (U := U) v x := by
  have := SphereComparison.realization_compact X
  let f : C(↥|X|, Plane ℝ (m+3) ⊤) := ⟨fun x => (adj (X := PlaneSpace m) v x).down,
    continuous_uliftDown.comp (adj (X := PlaneSpace m) v).hom.continuous⟩
  obtain ⟨L,g,hg⟩ := TOP05.Grassmann.reduction.{1}.1 ℝ (m+3) _ f
  refine ⟨L,?_⟩
  intro N hN
  have h (x : |X|) : (f x).space ≤ flag ℝ N := by
    rw [← hg x]
    exact (finite_supported (g x)).trans (flag_mono _ hN)
  choose w hw using fun x => (stage_iff (f x) N).mpr (h x)
  have hc : Continuous w := (embedding_plane ℝ _ _).continuous_iff.mpr
    (f.continuous.congr fun x => (hw x).symm)
  exact ⟨⟨w,hc⟩,fun x => congrArg Plane.space (hw x)⟩

lemma splitStage (v : X ⟶ (vectorStages U).obj m)
    (p : Δ[0] ⟶ (vectorStages U).obj (m+n+3))
    (w : C(↥|X|, Pl (m+3) (m+n+3+3))) (hw : ∀ x, (w x).space = spaceAt (U := U) v x) :
    ∃ (b : X ⟶ (vectorStages U).obj n) (d : X ⟶ (vectorStages U).obj (m+n+3)),
      (∀ x, spaceAt (U := U) b x = (sub (w x))ᗮ.map (pad _)) ∧
      (∀ x, spaceAt (U := U) d x = LinearMap.range (splitMap (w x))) ∧
      Nonempty (SSet.Homotopy ((stdSimplex.isTerminalObj₀.from X ≫ p) ≫ stageMap U (m+n+3))
        (d ≫ stageMap U (m+n+3))) ∧
      SumClass (v ≫ stageMap U m) (b ≫ stageMap U n)
        (stdSimplex.isTerminalObj₀.from X ≫ p ≫ stageMap U (m+n+3)) := by
  let a := (adj (X := PlaneSpace (m+n+3)) p default).down
  obtain ⟨c,H,hc,h₀,h₁⟩ := splitHomotopy
    (r := m+3) (N := m+n+3+3) (d := n+3) (by omega) a
  let g : |X| ⟶ PlaneSpace n := TopCat.ofHom
    ⟨fun x => ULift.up (c (w x)),continuous_uliftUp.comp (c.continuous.comp w.continuous)⟩
  let b := sSetTopAdj.homEquiv _ _ g
  have eb : adj b = g := (sSetTopAdj.homEquiv _ _).symm_apply_apply _
  let F : C(I × ↥|X|,Plane ℝ (m+n+3+3) ⊤) :=
    ⟨fun x => H (x.1,w x.2),H.continuous.comp (continuous_fst.prodMk (w.continuous.comp continuous_snd))⟩
  obtain ⟨d,hd,de⟩ := homotopyOfFamily (U := U) F (stdSimplex.isTerminalObj₀.from X ≫ p) (by
    intro x
    rw [pre,TopCat.comp_app,Subsingleton.elim (SSet.toTop.map _ x) default]
    exact (h₀ (w x)).symm)
  have hb (x : |X|) : spaceAt (U := U) (n := n) b x = (sub (w x))ᗮ.map (pad _) := by
    unfold spaceAt
    rw [eb]
    exact hc (w x)
  have he (x : |X|) : spaceAt (U := U) d x = LinearMap.range (splitMap (w x)) := by
    unfold spaceAt
    rw [de]
    exact h₁ (w x)
  refine ⟨b,d,hb,he,hd,m,n,v,b,d,⟨RelativeMorphism.Homotopy.refl _⟩,
    ⟨RelativeMorphism.Homotopy.refl _⟩,?_,?_⟩
  · rw [← Category.assoc]; exact hd
  · intro x z
    rw [he,← hw,hb,splitRange]

lemma factorAt [X.Finite] (a : X ⟶ BO U) :
    ∃ l : ℕ, ∀ k ≥ l, ∃ v : X ⟶ (vectorStages U).obj k, v ≫ stageMap U k = a := by
  obtain ⟨i,u,hu⟩ := Stable.factor (A := reindex ⋙ vectorStages U) a
  refine ⟨i.down,?_⟩
  intro k hk
  let f : i ⟶ (ULift.up k : ULift.{1} ℕ) := homOfLE hk
  exact ⟨u ≫ (reindex ⋙ vectorStages U).map f,by
    unfold stageMap
    rw [Category.assoc,colimit.w,hu]⟩

theorem evenComplement [X.Finite] (a : X ⟶ BO U) (p : Δ[0] ⟶ BO U) (lower : ℕ) :
    ∃ (m n : ℕ) (v : X ⟶ (vectorStages U).obj m) (b : X ⟶ (vectorStages U).obj n)
      (d : X ⟶ (vectorStages U).obj (m+n+3)) (w : C(↥|X|, Pl (m+3) (m+n+3+3))),
      lower ≤ m ∧ lower ≤ n ∧ Even (m+3) ∧ Even (n+3) ∧
      v ≫ stageMap U m = a ∧ (∀ x, (w x).space = spaceAt (U := U) v x) ∧
      (∀ x, spaceAt (U := U) b x = (sub (w x))ᗮ.map (pad _)) ∧
      (∀ x, spaceAt (U := U) d x = LinearMap.range (splitMap (w x))) ∧
      Nonempty (SSet.Homotopy (stdSimplex.isTerminalObj₀.from X ≫ p) (d ≫ stageMap U (m+n+3))) ∧
      SumClass a (b ≫ stageMap U n) (stdSimplex.isTerminalObj₀.from X ≫ p) := by
  obtain ⟨i,hi⟩ := factorAt a
  obtain ⟨j,hj⟩ := factorAt p
  let m := 2*(lower+i)+1
  obtain ⟨v,hv⟩ := hi m (by unfold m; omega)
  obtain ⟨l,hl⟩ := finiteSupport (U := U) v
  let n := 2*(lower+j+l)+1
  obtain ⟨q,hq⟩ := hj (m+n+3) (by unfold n; omega)
  obtain ⟨w,hw⟩ := hl (m+n+3+3) (by unfold n; omega)
  obtain ⟨b,d,hb,hd,h,H⟩ := splitStage (U := U) v q w hw
  rw [Category.assoc,hq] at h
  rw [hv,hq] at H
  exact ⟨m,n,v,b,d,w,by unfold m; omega,by unfold n; omega,
    ⟨lower+i+2,by unfold m; omega⟩,⟨lower+j+l+2,by unfold n; omega⟩,hv,hw,hb,hd,h,H⟩

theorem complement [X.Finite] (a : X ⟶ BO U) (p : Δ[0] ⟶ BO U) :
    ∃ η : X ⟶ BO U, SumClass a η (stdSimplex.isTerminalObj₀.from X ≫ p) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := evenComplement a p 0
  exact ⟨_,h⟩
end IndexGeometry.TOP08.Difference.Whitney

namespace IndexGeometry.TOP08.Difference.Join
open scoped unitInterval Topology InnerProductSpace
open NormedSpace Filter WithLp
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [TopologicalSpace B]
  {E F G D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

variable {S : B → Submodule ℝ E} {T : B → Submodule ℝ F} {U : B → Submodule ℝ G}

def extend (f : B → E → F) (h : ∀ x u, u ∈ S x → ‖u‖ = 1 → f x u ∈ T x ∧ ‖f x u‖ = 1)
    (hf : ContinuousOn (fun p : B × E => f p.1 p.2) (unit S)) : Radial S T := by
  let a := fun (x : B) (u : E) => ‖u‖ • f x (NormedSpace.normalize u)
  have hn (x : B) (u : E) (hu : u ∈ S x) (e : u ≠ 0) :
      (x,NormedSpace.normalize u) ∈ unit S :=
    ⟨(S x).smul_mem _ hu,norm_normalize e⟩
  have len (x : B) (u : E) (hu : u ∈ S x) : ‖a x u‖ = ‖u‖ := by
    by_cases e : u = 0
    · simp [a,e]
    have t := hn x u hu e
    simp [a,norm_smul,(h x _ t.1 t.2).2]
  refine ⟨a,?_,len,?_,?_⟩
  · intro x u hu
    by_cases e : u = 0
    · simp [a,e]
    have t := hn x u hu e
    exact (T x).smul_mem _ (h x _ t.1 t.2).1
  · intro x u _ c hc
    rcases hc.eq_or_lt with rfl|hc
    · simp [a]
    simp [a,normalize_smul_of_pos hc,norm_smul,abs_of_pos hc,smul_smul]
  · intro p hp
    by_cases e : p.2 = 0
    · have z : a p.1 p.2 = 0 := by simp [a,e]
      unfold ContinuousWithinAt
      dsimp only
      rw [z,tendsto_zero_iff_norm_tendsto_zero]
      have lim : Tendsto (fun q : B × E => ‖q.2‖) (𝓝[total S] p) (𝓝 0) := by
        simpa [e] using (continuous_snd.norm.continuousWithinAt (s := total S) (x := p)).tendsto
      exact lim.congr' (eventually_mem_nhdsWithin.mono fun q hq => (len _ _ hq).symm)
    let n := fun q : B × E => (q.1,NormedSpace.normalize q.2)
    have nc : ContinuousAt n p := continuousAt_fst.prodMk
      ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.mpr e)).smul continuousAt_snd)
    have nm : n ⁻¹' unit S ∈ 𝓝[total S] p := by
      filter_upwards [eventually_mem_nhdsWithin,
        (continuous_snd.continuousAt.eventually_ne e).filter_mono
          (nhdsWithin_le_nhds (s := total S))] with q hq hne
      exact hn _ _ hq hne
    exact continuous_snd.norm.continuousWithinAt.smul
      ((hf (n p) (hn _ _ hp e)).comp_of_preimage_mem_nhdsWithin nc.continuousWithinAt nm)

namespace Radial

lemma extUnit (a b : Radial S T)
    (h : ∀ x u, u ∈ S x → ‖u‖ = 1 → a.act x u = b.act x u) (x : B) (u : E) (hu : u ∈ S x) :
    a.act x u = b.act x u := by
  by_cases e : u = 0
  · exact (norm_eq_zero.mp ((a.length x u hu).trans (by rw [e,norm_zero]))).trans
      (norm_eq_zero.mp ((b.length x u hu).trans (by rw [e,norm_zero]))).symm
  have m : NormedSpace.normalize u ∈ S x := (S x).smul_mem _ hu
  have eq := congrArg (‖u‖ • ·) (h x _ m (norm_normalize e))
  rwa [← a.scale _ _ m _ (norm_nonneg _),← b.scale _ _ m _ (norm_nonneg _),norm_smul_normalize] at eq

end Radial


omit [TopologicalSpace B] in
lemma sum_mem {x : B} {v : SumSpace E F} :
    v ∈ sum S T x ↔ v.fst ∈ S x ∧ v.snd ∈ T x := Iff.rfl

namespace Radial
variable {W : B → Submodule ℝ D}

lemma Deforms.onUnit {a b : Radial S T} (h : Deforms a b) :
    ∃ H : a.onUnit.Homotopy b.onUnit, ∀ p, (H p).val.1 = p.2.val.1 := by
  obtain ⟨F,h₀,h₁⟩ := h
  let q : I × ↥(unit S) → ↥(unit (param S)) :=
    fun p => ⟨((p.1,p.2.val.1),p.2.val.2),p.2.property⟩
  have hq : Continuous q := by
    exact ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd).fst).prodMk
      (continuous_subtype_val.comp continuous_snd).snd).subtype_mk _
  let r : ↥(unit (param T)) → ↥(unit T) := fun p => ⟨(p.val.1.2,p.val.2),p.property⟩
  have hr : Continuous r :=
    (continuous_subtype_val.fst.snd.prodMk continuous_subtype_val.snd).subtype_mk _
  refine ⟨⟨⟨_,hr.comp (F.onUnit.continuous.comp hq)⟩,?_,?_⟩,fun _ => rfl⟩
  · intro x; exact Subtype.ext (Prod.ext rfl (h₀ _ _ x.property.1))
  · intro x; exact Subtype.ext (Prod.ext rfl (h₁ _ _ x.property.1))

lemma Deforms.join {a b : Radial S T} {c d : Radial U W}
    (h : Deforms a b) (k : Deforms c d) : Deforms (a.join c) (b.join d) := by
  obtain ⟨F,h₀,h₁⟩ := h
  obtain ⟨G,k₀,k₁⟩ := k
  refine ⟨F.join G,?_,?_⟩
  · intro x v hv
    exact congrArg (toLp 2) (Prod.ext (h₀ x v.fst hv.1) (k₀ x v.snd hv.2))
  · intro x v hv
    exact congrArg (toLp 2) (Prod.ext (h₁ x v.fst hv.1) (k₁ x v.snd hv.2))

lemma Inverse.join {a : Radial S T} {b : Radial T S} {c : Radial U W} {d : Radial W U}
    (h : Inverse a b) (k : Inverse c d) : Inverse (a.join c) (b.join d) :=
  ⟨h.1.join k.1,h.2.join k.2⟩

lemma idInverse (S : B → Submodule ℝ E) : Inverse (id S) (id S) := by
  have h : Deforms ((id S).comp (id S)) (id S) :=
    ⟨(id S).fixed,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  exact ⟨h,h⟩
end Radial

section Cancellation
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : B → Submodule ℝ V}

lemma cancelLast_act (g : Radial S T) (N : B → Submodule ℝ V) (x : B)
    (p : SumSpace (SumSpace E V) V) :
    (cancelLast g N).act x p = (g.join (.id (full B V))).act x ((lastPair S N).act x p) := rfl

lemma pairRotation (a b : ℝ) (hab : a^2 + b^2 = 1) (u v : V) :
    ‖a • u - b • v‖ ^ 2 + ‖b • u + a • v‖ ^ 2 = ‖u‖^2 + ‖v‖^2 := by
  simp only [norm_sub_sq_real,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linear_combination (‖u‖^2 + ‖v‖^2) * hab

/-- Rotate in the two copies of the reference. The middle block
stays orthogonal to each rotating component. -/
def turn (N : B → Submodule ℝ V) (a b : I → ℝ) (ha : Continuous a) (hb : Continuous b)
    (h : ∀ t, a t ^ 2 + b t ^ 2 = 1) :
    Radial (param (sum (sum N (perp N)) N)) (param (sum (full B V) N)) where
  act x p := toLp 2 ((a x.1 • p.fst.fst - b x.1 • p.snd) + p.fst.snd,
    b x.1 • p.fst.fst + a x.1 • p.snd)
  mem x p hp := ⟨trivial,(N x.2).add_mem ((N x.2).smul_mem _ hp.1.1) ((N x.2).smul_mem _ hp.2)⟩
  length x p hp := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),prod_norm_sq_eq_of_L2,
      prod_norm_sq_eq_of_L2,prod_norm_sq_eq_of_L2]
    let u := p.fst.fst
    let v := p.snd
    let w := p.fst.snd
    change ‖(a x.1 • u - b x.1 • v) + w‖^2 + ‖b x.1 • u + a x.1 • v‖^2 =
      ‖u‖^2 + ‖w‖^2 + ‖v‖^2
    have hmem : a x.1 • u - b x.1 • v ∈ N x.2 :=
      (N x.2).sub_mem ((N x.2).smul_mem _ hp.1.1) ((N x.2).smul_mem _ hp.2)
    rw [norm_pair (N := N) (x := x.2) (w := w) hmem hp.1.2,add_right_comm,
      pairRotation _ _ (h _) u v,add_right_comm]
  scale x p _ c _ := by
    simp only [smul_fst,smul_snd,← toLp_smul,Prod.smul_mk]
    apply congrArg (toLp 2)
    apply Prod.ext <;> dsimp only <;> module
  cont := by apply Continuous.continuousOn; fun_prop

theorem cancelFirst (f : Radial S N) :
    Radial.Deforms (restore N (subtract f))
      (((Radial.id (full B V)).join f).comp (signed S N)) := by
  let a := fun t : I => Real.cos (Real.pi / 2 * t.val)
  let b := fun t : I => Real.sin (Real.pi / 2 * t.val)
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  let L := turn N a b ha hb (fun _ => Real.cos_sq_add_sin_sq _)
  let R := (f.join (.id (perp N))).join (.id N)
  refine ⟨L.comp R.fixed,?_,?_⟩
  · intro x p _
    change toLp 2 ((a 0 • f.act x p.fst.fst - b 0 • p.snd) + p.fst.snd,
      b 0 • f.act x p.fst.fst + a 0 • p.snd) = toLp 2 (f.act x p.fst.fst + p.fst.snd,p.snd)
    simp [a,b]
  · intro x p _
    change toLp 2 ((a 1 • f.act x p.fst.fst - b 1 • p.snd) + p.fst.snd,
      b 1 • f.act x p.fst.fst + a 1 • p.snd) = toLp 2 (-p.snd + p.fst.snd,f.act x p.fst.fst)
    simp [a,b]

namespace LinearIdentification
variable {f : Radial S T}

lemma isInverse (e : LinearIdentification f) : Radial.Inverse f e.inverse :=
  ⟨⟨(Radial.id S).fixed,fun x u hu => (e.left x u hu).symm,fun _ _ _ => rfl⟩,
    ⟨(Radial.id T).fixed,fun x u hu => (e.right x u hu).symm,fun _ _ _ => rfl⟩⟩

def fibre (e : LinearIdentification f) (x : B) : S x ≃ₗᵢ[ℝ] T x where
  toFun u := ⟨f.act x u.val,f.mem _ _ u.property⟩
  invFun v := ⟨e.back x v.val,e.into _ _ v.property⟩
  left_inv u := Subtype.ext (e.left x _ u.property)
  right_inv v := Subtype.ext (e.right x _ v.property)
  map_add' u v := Subtype.ext (by simpa using e.linear x u.val v.val 1)
  map_smul' c v := by
    have h0 : f.act x 0 = 0 := norm_eq_zero.mp ((f.length x _ (S x).zero_mem).trans norm_zero)
    exact Subtype.ext (by simpa [h0] using e.linear x 0 v.val c)
  norm_map' u := f.length x _ u.property

lemma after {g : Radial U S} {b : Radial S U} (e : LinearIdentification f)
    (h : g.Inverse b) : (f.comp g).Inverse (b.comp e.inverse) := by
  obtain ⟨⟨P,h₀,h₁⟩,⟨Q,k₀,k₁⟩⟩ := h
  refine ⟨⟨P,?_,h₁⟩,⟨f.fixed.comp (Q.comp e.inverse.fixed),?_,?_⟩⟩
  · intro x u hu
    change P.act (0,x) u = b.act x (e.back x (f.act x (g.act x u)))
    rw [e.left _ _ (g.mem x u hu)]
    exact h₀ x u hu
  · intro x u hu
    exact congrArg (f.act x) (k₀ x _ (e.into x u hu))
  · intro x u hu
    exact (congrArg (f.act x) (k₁ x _ (e.into x u hu))).trans (e.right x u hu)
end LinearIdentification

variable [FiniteDimensional ℝ V]
lemma perpContinuous (h : ContinuousProjection N) : ContinuousProjection (perp N) := by
  unfold ContinuousProjection perp
  simp_rw [Submodule.starProjection_orthogonal_val]
  exact continuous_snd.sub h

omit [TopologicalSpace B] in
lemma split_eq {x : B} {v w : V} (hv : v ∈ N x) (hw : w ∈ perp N x) :
    (N x).starProjection (v+w) = v ∧ (N x)ᗮ.starProjection (v+w) = w := by
  have e := Submodule.eq_starProjection_of_mem_orthogonal' hv hw (rfl : v+w = v+w)
  exact ⟨e,by rw [Submodule.starProjection_orthogonal_val,e,add_sub_cancel_left]⟩

def trivialization (h : ContinuousProjection N) : LinearIdentification (trivialize N) where
  linear x u v c := by
    simp only [trivialize,add_fst,add_snd,smul_fst,smul_snd,smul_add]
    abel
  back x u := toLp 2 ((N x).starProjection u,(N x)ᗮ.starProjection u)
  continuous := (prod_continuous_toLp _ _ _).comp
    (Continuous.prodMk (show Continuous _ from h) (show Continuous _ from perpContinuous h))
  into x u _ := ⟨(N x).starProjection_apply_mem u,(N x)ᗮ.starProjection_apply_mem u⟩
  left x u hu := by
    have e := split_eq (N := N) (x := x) (v := u.fst) (w := u.snd) hu.1 hu.2
    exact congrArg (toLp 2) (Prod.ext e.1 e.2)
  right x u _ := Submodule.starProjection_add_starProjection_orthogonal (K := N x) u

theorem subtractInverse (h : ContinuousProjection N) {f : Radial S N} {g : Radial N S}
    (hf : f.Inverse g) :
    (subtract f).Inverse ((g.join (.id (perp N))).comp (trivialization h).inverse) :=
  (trivialization h).after (hf.join (Radial.idInverse _))

lemma pair_ext {A C : Type*} {u v : SumSpace A C} (l : u.fst = v.fst) (r : u.snd = v.snd) :
    u = v := congrArg (toLp 2) (Prod.ext l r)

def lastIdentification (S : B → Submodule ℝ E) (h : ContinuousProjection N) :
    LinearIdentification (lastPair S N) where
  linear x u v c := by
    apply pair_ext
    · rfl
    · change (u.fst.snd + c • v.fst.snd) + (u.snd + c • v.snd) =
        (u.fst.snd + u.snd) + c • (v.fst.snd + v.snd)
      rw [smul_add]; abel
  back x p := toLp 2 (toLp 2 (p.fst,(N x).starProjection p.snd),(N x)ᗮ.starProjection p.snd)
  continuous := by
    have c : Continuous (fun z : B × SumSpace E V => (z.1,z.2.snd)) := by fun_prop
    have a := (show Continuous _ from h).comp c
    have b := (show Continuous _ from perpContinuous h).comp c
    exact (prod_continuous_toLp _ _ _).comp
      (((prod_continuous_toLp _ _ _).comp (((WithLp.continuous_fst ..).comp
        continuous_snd).prodMk a)).prodMk b)
  into x p hp := ⟨⟨hp.1,(N x).starProjection_apply_mem p.snd⟩,(N x)ᗮ.starProjection_apply_mem p.snd⟩
  left x p hp := by
    have e := split_eq (N := N) (x := x) (v := p.fst.snd) (w := p.snd) hp.1.2 hp.2
    exact pair_ext (pair_ext rfl e.1) e.2
  right x p _ := pair_ext rfl (Submodule.starProjection_add_starProjection_orthogonal (K := N x) p.snd)

def signedIdentification (S : B → Submodule ℝ E) (h : ContinuousProjection N) :
    LinearIdentification (signed S N) where
  linear x u v c := by
    apply pair_ext
    · change -(u.snd + c • v.snd) + (u.fst.snd + c • v.fst.snd) =
        (-u.snd + u.fst.snd) + c • (-v.snd + v.fst.snd)
      rw [smul_add,smul_neg]; abel
    · rfl
  back x p := toLp 2 (toLp 2 (p.snd,(N x)ᗮ.starProjection p.fst),-(N x).starProjection p.fst)
  continuous := by
    have c : Continuous (fun z : B × SumSpace V E => (z.1,z.2.fst)) := by fun_prop
    have a := (show Continuous _ from h).comp c
    have b := (show Continuous _ from perpContinuous h).comp c
    exact (prod_continuous_toLp _ _ _).comp
      (((prod_continuous_toLp _ _ _).comp (((WithLp.continuous_snd ..).comp
        continuous_snd).prodMk b)).prodMk a.neg)
  into x p hp := ⟨⟨hp.2,(N x)ᗮ.starProjection_apply_mem p.fst⟩,
    (N x).neg_mem ((N x).starProjection_apply_mem p.fst)⟩
  left x p hp := by
    have e := split_eq (N := N) (x := x) (v := -p.snd) (w := p.fst.snd) ((N x).neg_mem hp.2) hp.1.2
    exact pair_ext (pair_ext rfl e.2) ((congrArg Neg.neg e.1).trans (neg_neg _))
  right x p _ := by
    refine pair_ext ?_ rfl
    change -(-(N x).starProjection p.fst) + (N x)ᗮ.starProjection p.fst = p.fst
    rw [neg_neg,Submodule.starProjection_add_starProjection_orthogonal]

end Cancellation
end IndexGeometry.TOP08.Difference.Join

namespace IndexGeometry.TOP08.Difference.Join
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [TopologicalSpace B]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : B → Submodule ℝ E} {T : B → Submodule ℝ F}

theorem radialOfUnit (f : C(↥(unit S),↥(unit T))) (hf : ∀ p, (f p).val.1 = p.val.1) :
    ∃ a : Radial S T, a.onUnit = f := by
  classical
  let g : B → E → F := fun x v =>
    if h : (x,v) ∈ unit S then (f ⟨(x,v),h⟩).val.2 else 0
  have e (p : ↥(unit S)) : g p.val.1 p.val.2 = (f p).val.2 := dite_eq_left p.property
  have hm (x : B) (v : E) (hv : v ∈ S x) (h : ‖v‖ = 1) : g x v ∈ T x ∧ ‖g x v‖ = 1 := by
    let p : ↥(unit S) := ⟨(x,v),hv,h⟩
    change g p.val.1 p.val.2 ∈ T p.val.1 ∧ ‖g p.val.1 p.val.2‖ = 1
    rw [e,← hf p]
    exact (f p).property
  have hc : ContinuousOn (fun p : B × E => g p.1 p.2) (unit S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp f.continuous).snd.congr fun p => (e p).symm
  refine ⟨extend g hm hc,?_⟩
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  refine Prod.ext (hf p).symm ?_
  change ‖p.val.2‖ • g p.val.1 (NormedSpace.normalize p.val.2) = _
  rw [NormedSpace.normalize_eq_self_of_norm_eq_one p.property.2,p.property.2,one_smul,e]

lemma deforms_iff (a b : Radial S T) :
    a.Deforms b ↔ ∃ H : a.onUnit.Homotopy b.onUnit, ∀ p, (H p).val.1 = p.2.val.1 := by
  refine ⟨Radial.Deforms.onUnit,?_⟩
  rintro ⟨H,h⟩
  let k : ↥(unit (param S)) → I × ↥(unit S) := fun p =>
    (p.val.1.1,⟨(p.val.1.2,p.val.2),p.property⟩)
  have ck : Continuous k :=
    continuous_subtype_val.fst.fst.prodMk
      ((continuous_subtype_val.fst.snd.prodMk continuous_subtype_val.snd).subtype_mk _)
  let f : C(↥(unit (param S)),↥(unit (param T))) := {
    toFun := fun p => ⟨((p.val.1.1,(H (k p)).val.1),(H (k p)).val.2),(H (k p)).property⟩
    continuous_toFun := by
      have c := continuous_subtype_val.comp (H.continuous.comp ck)
      exact ((continuous_subtype_val.fst.fst.prodMk c.fst).prodMk c.snd).subtype_mk _ }
  obtain ⟨A,hA⟩ := radialOfUnit f (fun p => Prod.ext rfl (h (k p)))
  refine ⟨A,?_,?_⟩
  · intro x u hu
    have e (p : ↥(unit S)) : A.act (0,p.val.1) p.val.2 = a.act p.val.1 p.val.2 :=
      (congrArg (fun z => z.val.2) (DFunLike.congr_fun hA
        (⟨((0,p.val.1),p.val.2),p.property⟩ : ↥(unit (param S))))).trans
        (congrArg (fun z => z.val.2) (H.apply_zero p))
    exact Radial.extUnit
      { act := fun y v => A.act (0,y) v
        mem := fun _ _ h => A.mem _ _ h
        length := fun _ _ h => A.length _ _ h
        scale := fun _ _ h => A.scale _ _ h
        cont := A.cont.comp ((continuous_const.prodMk continuous_fst).prodMk
          continuous_snd).continuousOn (fun _ h => h) }
      a (fun y v hv hv' => e ⟨(y,v),hv,hv'⟩) x u hu
  · intro x u hu
    have e (p : ↥(unit S)) : A.act (1,p.val.1) p.val.2 = b.act p.val.1 p.val.2 :=
      (congrArg (fun z => z.val.2) (DFunLike.congr_fun hA
        (⟨((1,p.val.1),p.val.2),p.property⟩ : ↥(unit (param S))))).trans
        (congrArg (fun z => z.val.2) (H.apply_one p))
    exact Radial.extUnit
      { act := fun y v => A.act (1,y) v
        mem := fun _ _ h => A.mem _ _ h
        length := fun _ _ h => A.length _ _ h
        scale := fun _ _ h => A.scale _ _ h
        cont := A.cont.comp ((continuous_const.prodMk continuous_fst).prodMk
          continuous_snd).continuousOn (fun _ h => h) }
      b (fun y v hv hv' => e ⟨(y,v),hv,hv'⟩) x u hu

end IndexGeometry.TOP08.Difference.Join

namespace IndexGeometry.TOP08.Difference.Whitney
open JointTopology.Bundles JointTopology.Bundles.Grass Charts Schubert
open CategoryTheory Limits SSet Ordered Stable Stable.UnitSphere
open Support.UnitSphereGeometry (square_eq_sum)
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000
variable {A : TopCat.{1}} {X : Base} {U : RealTower} {m N : ℕ}

lemma normalContinuous (w : C(A,Pl (m+3) N)) : Join.ContinuousProjection (normalField w) :=
  by
    have a : Continuous (fun p : A × Euc ℝ N => (w p.1,p.2)) :=
      (w.continuous.comp continuous_fst).prodMk continuous_snd
    have b := (projContinuous (r := m+3) (N := N)).comp a
    unfold Join.ContinuousProjection normalField
    exact b

theorem unitPullback (v : A ⟶ PlaneSpace m) (w : C(A,Pl (m+3) N))
    (hw : ∀ x, (w x).space = (v x).down.space) :
    IsPullback (projection w) (sphereMap v w hw) v (UnitSphere.proj m) := by
  refine IsPullback.mk' rfl ?_ ?_
  · intro Y f g h k
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext (ConcreteCategory.congr_hom h x)
      (pad_inj ℝ N (congrArg (fun z : UnitSphere.Total m => z.down.val.2)
        (ConcreteCategory.congr_hom k x)))
  · intro Y f g h
    let z : Y → Seq := fun y => (g y).down.val.2
    have ez (y : Y) : (v (f y)).down = (g y).down.val.1 :=
      congrArg ULift.down (ConcreteCategory.congr_hom h y)
    have hz (y : Y) : z y ∈ (w (f y)).space := by
      rw [hw,ez]
      exact (g y).down.property.1
    have e (y : Y) : pad N (clip N (z y)) = z y :=
      pad_clip (finite_supported _ (hz y))
    have hs (y : Y) : (f y,clip N (z y)) ∈ Join.unit (normalField w) := by
      constructor
      · change pad N (clip N (z y)) ∈ (w (f y)).space
        rw [e]; exact hz y
      · change ‖clip N (z y)‖ = 1
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← pad_square,e,one_pow]
        exact (g y).down.property.2
    have cz : Continuous z := Support.UnitSphereGeometry.cv.comp g.hom.continuous
    refine ⟨TopCat.ofHom ⟨fun y => ⟨_,hs y⟩,(f.hom.continuous.prodMk
      ((clip_cont ℝ N).comp cz)).subtype_mk hs⟩,rfl,?_⟩
    apply ConcreteCategory.hom_ext
    intro y
    exact ULift.ext (Subtype.ext (Prod.ext (ez y) (e y)))

theorem singularPullback (v : X ⟶ (vectorStages U).obj m)
    (w : C(↥|X|,Pl (m+3) N)) (hw : ∀ x, (w x).space = spaceAt (U := U) v x) :
    IsPullback (SphereSpec.proj (projection w))
      (SphereSpec.ev (projection w) ≫ TopCat.toSSet.map
        (sphereMap (Suspension.adj (X := PlaneSpace m) v) w hw))
      v (sing m) := by
  let a := Suspension.adj (X := PlaneSpace m) v
  have h := (IsPullback.of_hasPullback (sSetTopAdj.unit.app X)
    (TopCat.toSSet.map (projection w))).paste_vert (TopCat.toSSet.map_isPullback (unitPullback a w hw))
  have he : sSetTopAdj.unit.app X ≫ TopCat.toSSet.map a = v := by
    erw [← Adjunction.homEquiv_unit sSetTopAdj]
    exact (sSetTopAdj.homEquiv X (PlaneSpace m)).apply_symm_apply v
  rw [he] at h
  exact h
end IndexGeometry.TOP08.Difference.Whitney

namespace IndexGeometry.TOP08.Difference.Whitney
open JointTopology.Bundles JointTopology.Bundles.Grass Frames Charts Schubert
open CategoryTheory Limits SSet Ordered Stable Stable.UnitSphere
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
variable {A : TopCat.{1}} {X : Base} {U : RealTower} {m N : ℕ}

lemma split_inverse (w : C(A,Pl (m+3) N)) (x : A) (u : Std ℝ N) :
    let y := (Join.trivialization (normalContinuous w)).inverse.act x (eu u)
    splitMap (w x) u = weave (pad N y.fst, pad N y.snd) := rfl

theorem classifiedPullback {E : Base} {π : E ⟶ sphereStage m}
    {f : (vectorStages U).obj m ⟶ sphereStage m} {i : TopCat.toSSet.obj (Total m) ⟶ E}
    (H : IsPullback (sing m) i f π) (v : X ⟶ (vectorStages U).obj m)
    (w : C(↥|X|,Pl (m+3) N)) (hw : ∀ x, (w x).space = spaceAt (U := U) v x) :
    IsPullback (SphereSpec.proj (projection w))
      ((SphereSpec.ev (projection w) ≫ TopCat.toSSet.map
        (sphereMap (Suspension.adj (X := PlaneSpace m) v) w hw)) ≫ i)
      (v ≫ f) π :=
  (singularPullback (U := U) v w hw).paste_vert H

end IndexGeometry.TOP08.Difference.Whitney

namespace IndexGeometry.TOP08.Difference.Whitney
open JointTopology.Bundles JointTopology.Bundles.Grass Frames Charts Schubert Models
open CategoryTheory Limits SSet Ordered Stable Stable.UnitSphere
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000
variable {A : TopCat.{1}} {X : Base} {m N : ℕ}

lemma closedOverBase {B Y F : Type*} [TopologicalSpace B] [TopologicalSpace Y]
    [TopologicalSpace F] [CompactSpace F] [T2Space Y]
    (p : C(Y,B)) (g : B × F → Y) (c : Continuous g) (h : ∀ z, p (g z) = z.1) :
    IsClosedMap g := by
  intro S hs
  let k : Y × F → B × F := fun z => (p z.1,z.2)
  have ck : Continuous k := (p.continuous.comp continuous_fst).prodMk continuous_snd
  have e : g '' S = Prod.fst '' (k ⁻¹' S ∩ {z | g (k z) = z.1}) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have a : k (g z,z.2) = z := Prod.ext (h z) rfl
      exact ⟨(g z,z.2),⟨show k _ ∈ S by rwa [a],congrArg g a⟩,rfl⟩
    · rintro ⟨z,⟨hz,hg⟩,rfl⟩
      exact ⟨k z,hz,hg⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ ((hs.preimage ck).inter
    (isClosed_eq (c.comp ck) continuous_fst))

abbrev SphereFibre (m : ℕ) := Support.UnitSphereGeometry.S (m+3)

lemma localFrame (w : C(A,Pl (m+3) N)) (x : A) :
    ∃ U : Set A, IsOpen U ∧ x ∈ U ∧ ∃ a : C(U,Stiefel ℝ (m+3) ↑N),
      ∀ u, LinearMap.range (a u).eval = (w u.val).space := by
  obtain ⟨P,hP,_⟩ := (principal ℝ (m+3) (by omega)).1 N
  obtain ⟨c,_,hc⟩ := P.covers (w x)
  let U := w ⁻¹' c.baseSet
  let k : U → c.baseSet := fun u => ⟨w u.val,u.property⟩
  have ck : Continuous k := (w.continuous.comp continuous_subtype_val).subtype_mk _
  have ca : Continuous (fun u => c.section (k u)) :=
    continuous_subtype_val.comp (c.trivialization.symm.continuous.comp
      (ck.prodMk continuous_const))
  refine ⟨U,c.isOpen_baseSet.preimage w.continuous,hc,⟨_,ca⟩,fun u => ?_⟩
  have e := c.section_proj (k u)
  exact congrArg Plane.space ((congrFun hP _).symm.trans e)

lemma frame_norm (a : Stiefel ℝ (m+3) ↑N) (v : Euc ℝ (m+3)) :
    ‖clip N (a.eval (fun i => v i))‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← pad_square,pad_clip (supported a _)]
  exact Support.UnitSphereGeometry.length_eq (Grass.extend le_top a) v

lemma sphereChart [T2Space A] (w : C(A,Pl (m+3) N)) (x : A) :
    ∃ c : LocalChart (projection w) (SphereFibre m), x ∈ c.baseSet := by
  obtain ⟨U,ho,hx,a,ha⟩ := localFrame w x
  let D := (projection w) ⁻¹' U
  let p : C(D,U) := ⟨fun y => ⟨projection w y.val,y.property⟩,
    ((projection w).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let v : U × SphereFibre m → Seq := fun z => (a z.1).eval (fun i => z.2.down.val i)
  have cv : Continuous v := vector_cont.comp ((a.continuous.comp continuous_fst).prodMk
    (continuous_pi fun i => (PiLp.continuous_apply _ _ i).comp
      (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))))
  have padv (z) : pad N (clip N (v z)) = v z := pad_clip (supported (a z.1) _)
  have hv (z : U × SphereFibre m) : (z.1.val,clip N (v z)) ∈ Join.unit (normalField w) := by
    constructor
    · change pad N (clip N (v z)) ∈ (w z.1.val).space
      rw [padv,← ha]
      exact ⟨_,rfl⟩
    · exact (frame_norm (a z.1) z.2.down.val).trans (by simp)
  let g : U × SphereFibre m → D := fun z => ⟨⟨_,hv z⟩,z.1.property⟩
  have cg : Continuous g :=
    (((continuous_subtype_val.comp continuous_fst).prodMk ((clip_cont ℝ N).comp cv)).subtype_mk
      hv).subtype_mk _
  have pg (z) : p (g z) = z.1 := rfl
  have bg : Function.Bijective g := by
    constructor
    · rintro ⟨u,s⟩ ⟨u',s'⟩ e
      have eu : u = u' := congrArg p e
      subst u'
      have ev : v (u,s) = v (u,s') := (padv _).symm.trans
        ((congrArg (fun y : D => pad N y.val.val.2) e).trans (padv _))
      have eq := (a u).inj ev
      exact Prod.ext rfl (ULift.ext (Subtype.ext (by ext i; exact congrFun eq i)))
    · intro y
      have h : pad N y.val.val.2 ∈ LinearMap.range (a (p y)).eval := by
        rw [ha]
        exact y.val.property.1
      obtain ⟨b,hb⟩ := h
      let t : Euc ℝ (m+3) := WithLp.toLp 2 b
      have e : clip N ((a (p y)).eval (fun i => t i)) = y.val.val.2 :=
        (congrArg (clip N) hb).trans (clip_pad _)
      have ht : t ∈ Metric.sphere 0 1 := by
        rw [Metric.mem_sphere,dist_zero_right,← frame_norm (a (p y)),e]
        exact y.val.property.2
      exact ⟨(p y,ULift.up ⟨t,ht⟩),Subtype.ext (Subtype.ext (Prod.ext rfl e))⟩
  let H := (Equiv.ofBijective g bg).toHomeomorphOfContinuousClosed cg (closedOverBase p g cg pg)
  refine ⟨⟨U,ho,H.symm,fun y => ?_⟩,hx⟩
  exact congrArg (fun z : D => projection w z.val) (H.apply_symm_apply y)

def sphereBundle [T2Space A] (w : C(A,Pl (m+3) N)) :
    OrdinaryBundle (SphereFibre m) A (SphereTotal w) where
  proj := projection w
  continuous_proj := (projection w).hom.continuous
  index _ := PUnit.unit
  charts _ := Set.univ
  constant_index _ _ _ _ _ := Subsingleton.elim _ _
  covers x := by
    obtain ⟨c,h⟩ := sphereChart w x
    exact ⟨c,Set.mem_univ _,h⟩

theorem spherical [X.Finite] (w : C(↥|X|,Pl (m+3) N)) :
    SphereSpec.Spherical ⟨m+3,by omega⟩ (projection w) := by
  let := SphereComparison.realization_T2 X
  exact (Suspension.bundleConditions (B := X) (Y := SphereTotal w)
    (F := TopCat.of (SphereFibre m)) (sphereBundle w)).2 _ ⟨.refl _⟩

end IndexGeometry.TOP08.Difference.Whitney

namespace IndexGeometry.TOP08.Difference.Sampling
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open Ordered (Base Rank)
open Extension SphereSpec
open scoped Simplicial unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {B : Base} {E F G : TopCat.{1}} {p : E ⟶ |B|} {q : F ⟶ |B|} {r : G ⟶ |B|}

lemma sample_base (f : E ⟶ F) (h : f ≫ q = p) :
    sampleMap f h ≫ SphereSpec.proj q = SphereSpec.proj p := pullback.lift_fst _ _ _

lemma sample_ev (f : E ⟶ F) (h : f ≫ q = p) :
    sampleMap f h ≫ SphereSpec.ev q = SphereSpec.ev p ≫ TopCat.toSSet.map f := pullback.lift_snd _ _ _

lemma sample_comp (f : E ⟶ F) (g : F ⟶ G) (h : f ≫ q = p) (k : g ≫ r = q) :
    sampleMap f h ≫ sampleMap g k = sampleMap (f ≫ g) (by rw [Category.assoc,k,h] : _ ≫ r = p) := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ SphereSpec.proj r = _ ≫ SphereSpec.proj r
    rw [Category.assoc,sample_base,sample_base,sample_base]
  · change (_ ≫ _) ≫ SphereSpec.ev r = _ ≫ SphereSpec.ev r
    rw [Category.assoc,sample_ev,← Category.assoc,sample_ev,sample_ev,
      TopCat.toSSet.map_comp,Category.assoc]

lemma sample_id (p : E ⟶ |B|) : sampleMap (𝟙 E) (Category.id_comp p) = 𝟙 _ := by
  apply pullback.hom_ext
  · exact (sample_base _ _).trans (Category.id_comp _).symm
  · change _ ≫ SphereSpec.ev p = _ ≫ SphereSpec.ev p
    rw [sample_ev,TopCat.toSSet.map_id,Category.comp_id,Category.id_comp]

abbrev pt : Base := Δ[0]

def constant (f : E ⟶ F) (h : f ≫ q = p) : Ordinary p q pt :=
  ⟨⟨fun z => f z.1,f.hom.continuous.comp continuous_fst⟩,fun z => ConcreteCategory.congr_hom h z.1⟩

def inflate (g : SphereSpec.total p ⟶ SphereSpec.total q) (h : g ≫ SphereSpec.proj q = SphereSpec.proj p) : SimplicialMap p q pt :=
  ⟨fst _ _ ≫ g,by rw [Category.assoc,h]⟩

lemma represents (f : E ⟶ F) (h : f ≫ q = p) :
    Represents p q pt (constant f h) (inflate _ (sample_base f h)) := by
  apply (sSetTopAdj.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply,Adjunction.homEquiv_counit]
  change SSet.toTop.map ((fst _ _ ≫ sampleMap f h) ≫ SphereSpec.ev q) ≫ _ = _
  rw [Category.assoc,sample_ev,← Category.assoc,SSet.toTop.map_comp,
    Category.assoc,sSetTopAdj.counit_naturality]
  rfl

lemma inflate_iff {a b : SphereSpec.total p ⟶ SphereSpec.total q} (ha : a ≫ SphereSpec.proj q = SphereSpec.proj p)
    (hb : b ≫ SphereSpec.proj q = SphereSpec.proj p) :
    simRel p q pt ⊥ ⊥ (inflate a ha) (inflate b hb) ↔ OverHomotopy (SphereSpec.proj p) (SphereSpec.proj q) a b := by
  constructor
  · rintro ⟨H,h₀,h₁,w,_⟩
    let i : SphereSpec.total p ⟶ SphereSpec.total p ⊗ pt :=
      CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
    refine ⟨i ▷ Δ[1] ≫ H,?_,?_,?_⟩
    · rw [← Category.assoc,ι₀_comp,Category.assoc,h₀]
      simp [i,inflate]
    · rw [← Category.assoc,ι₁_comp,Category.assoc,h₁]
      simp [i,inflate]
    · rw [Category.assoc,w,whiskerRight_fst_assoc]
      simp [i,inflate,ha]
  · rintro ⟨H,h₀,h₁,w⟩
    refine ⟨(fst (SphereSpec.total p) pt) ▷ Δ[1] ≫ H,?_,?_,?_,?_⟩
    · rw [← Category.assoc,ι₀_comp,Category.assoc,h₀]; rfl
    · rw [← Category.assoc,ι₁_comp,Category.assoc,h₁]; rfl
    · rw [Category.assoc,w,whiskerRight_fst_assoc,(inflate a ha).property]
    · rintro i z t (h|h) <;> exact False.elim h

theorem onto [B.Finite] {n : Rank} (hp : Spherical n p) (hq : HLP q)
    (g : SphereSpec.total p ⟶ SphereSpec.total q) (hg : g ≫ SphereSpec.proj q = SphereSpec.proj p) :
    ∃ (f : E ⟶ F) (h : f ≫ q = p), OverHomotopy (SphereSpec.proj p) (SphereSpec.proj q) g (sampleMap f h) := by
  obtain ⟨a,j,hj,H⟩ := SphereComparison.absolute_comparison p q pt hp hq (inflate g hg)
  let f := TopCat.ofHom (X := E) (Y := F)
    (a.val.comp ⟨fun x => (x,default),continuous_id.prodMk continuous_const⟩)
  have h : f ≫ q = p := ConcreteCategory.hom_ext _ _ fun x => a.property (x,default)
  have eq : constant f h = a := by
    refine Subtype.ext (ContinuousMap.ext fun z => ?_)
    exact congrArg a.val (Prod.ext rfl (Subsingleton.elim default z.2))
  have e := represents f h
  rw [eq] at e
  have ej := (SphereComparison.uniqueRepresentative p q pt a).unique hj e
  rw [ej] at H
  exact ⟨f,h,(inflate_iff hg (sample_base f h)).mp H⟩

theorem faithful [B.Finite] {n : Rank} (hp : Spherical n p) (hq : HLP q)
    (a b : E ⟶ F) (ha : a ≫ q = p) (hb : b ≫ q = p) :
    OverHomotopy (SphereSpec.proj p) (SphereSpec.proj q) (sampleMap a ha) (sampleMap b hb) ↔
      ∃ H : a.hom.Homotopy b.hom, ∀ z, q (H z) = p z.2 := by
  rw [← inflate_iff (sample_base a ha) (sample_base b hb)]
  constructor
  · intro h
    obtain ⟨K,hK,_⟩ := SphereComparison.reflectRelative p q pt ⊥ ⊥ hp hq
      (represents a ha) (represents b hb) h
    exact ⟨{ toContinuousMap := ⟨fun z => K (z.1,z.2,default),
              K.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))⟩
             map_zero_left := fun x => K.apply_zero (x,default)
             map_one_left := fun x => K.apply_one (x,default) },
      fun z => hK (z.1,z.2,default)⟩
  · rintro ⟨K,hK⟩
    apply SphereComparison.fromOrdinary p q pt ⊥ ⊥ (represents a ha) (represents b hb)
    refine ⟨{ toContinuousMap := ⟨fun z => K (z.1,z.2.1),
                K.continuous.comp (continuous_fst.prodMk continuous_snd.fst)⟩
              map_zero_left := fun x => K.apply_zero x.1
              map_one_left := fun x => K.apply_one x.1 },
      fun z => hK (z.1,z.2.1),?_⟩
    rintro t z (⟨x,_⟩|⟨x,_⟩) <;> obtain ⟨_,u,_,_⟩ := KTheoryFoundations.Topology.exists_simplexMap_eq _ x <;> exact False.elim u.property

end IndexGeometry.TOP08.Difference.Sampling

namespace IndexGeometry.TOP08.Difference.Sampling
open CategoryTheory Limits HomotopicalAlgebra SSet MonoidalCategory CartesianMonoidalCategory
open Ordered (Base Rank)
open Extension
open scoped Simplicial SSet.modelCategoryQuillen
open private reverseOver transOver preOver from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {B X Y Z : Base} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

lemma post {a b : X ⟶ Y} {d : Y ⟶ Z} (h : OverHomotopy p q a b) (hd : d ≫ r = q) :
    OverHomotopy p r (a ≫ d) (b ≫ d) := by
  obtain ⟨H,h₀,h₁,w⟩ := h
  exact ⟨H ≫ d,by rw [← Category.assoc,h₀],by rw [← Category.assoc,h₁],
    by rw [Category.assoc,hd,w]⟩

lemma endOver {a b : X ⟶ Y} (h : OverHomotopy p q a b) : b ≫ q = p := by
  obtain ⟨H,_,h₁,w⟩ := h
  rw [← h₁,Category.assoc,w,← Category.assoc,ι₁_fst,Category.id_comp]

lemma transferComposite {a b : X ⟶ Y} {c d : Y ⟶ X} (hp : Fibration p)
    (h : OverHomotopy p q a b) (k : OverHomotopy q p c d)
    (e : OverHomotopy p p (a ≫ c) (𝟙 X)) : OverHomotopy p p (b ≫ d) (𝟙 X) := by
  have t := preOver k b
  rw [endOver h] at t
  have hc : c ≫ p = q := by
    obtain ⟨H,h₀,_,w⟩ := k
    rw [← h₀,Category.assoc,w,← Category.assoc,ι₀_fst,Category.id_comp]
  exact transOver hp (reverseOver hp (transOver hp (post h hc) t)) e

lemma fibrewise {a : X ⟶ Y} {b : Y ⟶ X} (ha : a ≫ q = p) (hb : b ≫ p = q)
    (h : OverHomotopy p p (a ≫ b) (𝟙 X)) (k : OverHomotopy q q (b ≫ a) (𝟙 Y)) :
    Fibrewise (𝟙 B) p q a := by
  apply FamilyExtension.fibrewiseOfInverse (ha.trans (Category.comp_id _).symm)
    (pullback.snd (𝟙 B) q ≫ b)
  · rw [Category.assoc,hb,← pullback.condition,Category.comp_id]
  · rw [← Category.assoc,pullback.lift_snd]
    exact h
  · rw [Category.assoc,pullback.condition]
    simpa only [Category.comp_id] using preOver k (pullback.snd (𝟙 B) q)

end IndexGeometry.TOP08.Difference.Sampling

namespace IndexGeometry.TOP08.Difference.Whitney
open CategoryTheory Limits SSet Ordered Extension Sampling Join
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000
variable {B : Base} {m n l N M L : ℕ}
  {w : C(↥|B|,Pl (m+3) N)} {v : C(↥|B|,Pl (n+3) M)} {u : C(↥|B|,Pl (l+3) L)}

lemma realize_base (a : FamilyMap w v) : realizeMap a ≫ singularProj v = singularProj w :=
  sample_base _ _

lemma realize_comp (a : FamilyMap w v) (b : FamilyMap v u) :
    realizeMap a ≫ realizeMap b = realizeMap (b.comp a) := by
  unfold realizeMap
  rw [sample_comp]
  rfl

lemma realize_id (w : C(↥|B|,Pl (m+3) N)) :
    realizeMap (w := w) (v := w) (.id _) = 𝟙 _ := sample_id (projection w)

variable [B.Finite]

theorem realize_onto (g : singularTotal w ⟶ singularTotal v)
    (hg : g ≫ singularProj v = singularProj w) :
    ∃ a : FamilyMap w v, OverHomotopy (singularProj w) (singularProj v) g (realizeMap a) := by
  obtain ⟨f,h,H⟩ := onto (spherical w) (spherical v).1 g hg
  obtain ⟨a,e⟩ := radialOfUnit (S := normalField w) (T := normalField v) f.hom
    (fun z => ConcreteCategory.congr_hom h (show SphereTotal w from z))
  have ef : TopCat.ofHom (X := SphereTotal w) (Y := SphereTotal v) a.onUnit = f :=
    TopCat.hom_ext e
  subst f
  exact ⟨a,H⟩

theorem realize_deforms (a b : FamilyMap w v) :
    OverHomotopy (singularProj w) (singularProj v) (realizeMap a) (realizeMap b) ↔
      a.Deforms b := by
  unfold realizeMap
  rw [faithful (spherical w) (spherical v).1,deforms_iff]
  rfl

theorem realize_inverse (a : FamilyMap w v) (b : FamilyMap v w) :
    OverHomotopy (singularProj w) (singularProj w) (realizeMap a ≫ realizeMap b) (𝟙 _) ↔
      (b.comp a).Deforms (.id _) := by
  rw [realize_comp,← realize_id w,realize_deforms]

theorem realize_fibrewise {a : FamilyMap w v} {b : FamilyMap v w} (h : a.Inverse b) :
    Fibrewise (𝟙 B) (singularProj w) (singularProj v) (realizeMap a) :=
  Sampling.fibrewise (realize_base a) (realize_base b)
    ((realize_inverse a b).mpr h.1) ((realize_inverse b a).mpr h.2)

theorem liftEquivalence (g : singularTotal w ⟶ singularTotal v)
    (hg : Fibrewise (𝟙 B) (singularProj w) (singularProj v) g) :
    ∃ (a : FamilyMap w v) (b : FamilyMap v w), a.Inverse b ∧
      OverHomotopy (singularProj w) (singularProj v) g (realizeMap a) := by
  have hp := SphereComparison.horns B _ _ (spherical w).1
  have hq := SphereComparison.horns B _ _ (spherical v).1
  obtain ⟨d,hd,h,k⟩ := FamilyExtension.inverse _ _ _ _ _ _ hp hq hg
  obtain ⟨a,H⟩ := realize_onto g (hg.choose.trans (Category.comp_id _))
  obtain ⟨b,K⟩ := realize_onto d hd
  exact ⟨a,b,⟨(realize_inverse a b).mp (transferComposite hp H K h),
    (realize_inverse b a).mp (transferComposite hq K H k)⟩,H⟩

end IndexGeometry.TOP08.Difference.Whitney

namespace IndexGeometry.TOP08.Difference.Comparison
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open Ordered Extension FamilyExtension
open scoped Simplicial
open private equivPre ExtensionObject.equivPost preOver from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {B X Y E : Base} {r : Rank} {π : E ⟶ Ordered.BG r}
  {f g : B ⟶ Ordered.BG r} {p : X ⟶ B} {q : Y ⟶ B} {i : X ⟶ E} {j : Y ⟶ E}

lemma encoded (P : IsPullback p i f π) (Q : IsPullback q j g π)
    (a : X ⟶ Y) (ha : a ≫ q = p) :
    encode P j a ≫ π = pullback.fst f π ≫ g := by
  rw [encode,Category.assoc,Category.assoc,← Q.w,← Category.assoc a,ha,
    ← Category.assoc,P.isoPullback_inv_fst]

lemma encode_iff (P : IsPullback p i f π) (Q : IsPullback q j g π)
    (a : X ⟶ Y) (ha : a ≫ q = p) :
    Fibrewise (𝟙 B) p q a ↔ IsComparison (encode P j a) g := by
  have R : IsPullback p P.isoPullback.hom (𝟙 _) (pullback.fst f π) :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id,P.isoPullback_hom_fst]⟩
  have h₁ := ha.trans (Category.comp_id p).symm
  have h₂ := encoded P Q a ha
  let l (x : Δ[0] ⟶ B) := pullback.lift (f := x ≫ 𝟙 B) (g := q)
    (pullback.fst x p) (pullback.snd x p ≫ a)
    (by rw [Category.assoc,h₁,pullback.condition_assoc])
  let k (x : Δ[0] ⟶ B) := pullback.lift (f := x ≫ g) (g := π)
    (pullback.fst x (pullback.fst f π)) (pullback.snd x (pullback.fst f π) ≫ encode P j a)
    (by rw [Category.assoc,h₂,pullback.condition_assoc])
  have check (x : Δ[0] ⟶ B) : Extension.Equivalence (l x) ↔ Extension.Equivalence (k x) := by
    have S := (IsPullback.of_hasPullback x p).paste_vert R
    have T := (IsPullback.of_hasPullback (x ≫ 𝟙 B) q).paste_vert Q
    rw [Category.comp_id] at S
    rw [Category.assoc,Category.id_comp] at T
    have h : l x ≫ T.isoPullback.hom = S.isoPullback.hom ≫ k x := by
      apply pullback.hom_ext
      · exact stdSimplex.ext₀
      · simp only [l,k,Category.assoc,IsPullback.isoPullback_hom_snd,
          pullback.lift_snd_assoc,pullback.lift_snd,IsPullback.isoPullback_hom_snd_assoc,
          encode,Iso.hom_inv_id_assoc]
    constructor
    · intro H
      have e := ExtensionObject.equivPost H T.isoPullback
      rw [h] at e
      simpa only [Iso.symm_hom,Iso.inv_hom_id_assoc] using equivPre e S.isoPullback.symm
    · intro H
      have e := equivPre H S.isoPullback
      rw [← h] at e
      simpa only [Iso.symm_hom,Category.assoc,Iso.hom_inv_id,Category.comp_id] using
        ExtensionObject.equivPost e T.isoPullback.symm
  exact ⟨fun h => ⟨h₂,fun x => (check x).mp (h.choose_spec x)⟩,
    fun h => ⟨h₁,fun x => (check x).mpr (h.choose_spec x)⟩⟩

lemma decode (P : IsPullback p i f π) (Q : IsPullback q j g π)
    {e : Comp π f} (he : IsComparison e g) :
    ∃ a : X ⟶ Y, Fibrewise (𝟙 B) p q a ∧ encode P j a = e := by
  have h : p ≫ g = (P.isoPullback.hom ≫ e) ≫ π := by
    rw [Category.assoc,he.choose,← Category.assoc,P.isoPullback_hom_fst]
  let a := Q.lift _ _ h
  have w : encode P j a = e := by rw [encode,show a ≫ j = _ from Q.lift_snd _ _ h,Iso.inv_hom_id_assoc]
  exact ⟨a,(encode_iff P Q a (Q.lift_fst _ _ _)).mpr (w.symm ▸ he),w⟩

lemma encode_homotopy (P : IsPullback p i f π) (Q : IsPullback q j g π)
    {a b : X ⟶ Y} (h : OverHomotopy p q a b) :
    OverHomotopy (pullback.fst f π ≫ g) π (encode P j a) (encode P j b) := by
  have k := preOver h P.isoPullback.inv
  rw [P.isoPullback_inv_fst] at k
  obtain ⟨H,h₀,h₁,w⟩ := k
  exact ⟨H ≫ j,by rw [← Category.assoc,h₀,Category.assoc];rfl,
    by rw [← Category.assoc,h₁,Category.assoc];rfl,
    by rw [Category.assoc,← Q.w,← Category.assoc,w,Category.assoc]⟩

end IndexGeometry.TOP08.Difference.Comparison

namespace IndexGeometry.TOP08.Difference.Comparison
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open Ordered Extension Stable Whitney FamilyExtension.Diagram
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000
variable {B E V : Base} {r : Rank} {π : E ⟶ Ordered.BG r}
  {J : V ⟶ Ordered.BG r} {z : B ⟶ Ordered.BG r} {v : B ⟶ V}

lemma fixedConcordance {a b : Comp π (v ≫ J)} (ha : IsComparison a z)
    (hb : IsComparison b z) (h : OverHomotopy (pullback.fst (v ≫ J) π ≫ z) π a b) :
    Concordant (J := J) ⟨v,a,ha⟩ ⟨v,b,hb⟩ := by
  let u := (⊥ : B.Subcomplex).ι
  obtain ⟨K,k₀,k₁,hK⟩ := h
  have hr : Rel a b z (incl π u rfl) := by
    refine ⟨K,k₀,k₁,hK,?_⟩
    apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro x
    exact False.elim (((pullback.fst (u ≫ v ≫ J) π).app i x.1).property)
  obtain ⟨D,h₁,h₂,h₃,h₄,_⟩ := fromRel ha hb hr
  exact ⟨fst _ _ ≫ v,D,by simp,by simp,h₁.trans (Category.assoc _ _ _).symm,h₂,h₃,h₄⟩

namespace Model
variable {m : ℕ} {U : RealTower} {ρ : E ⟶ sphereStage m}
  {f : (vectorStages U).obj m ⟶ sphereStage m}
  {i : TopCat.toSSet.obj (UnitSphere.Total m) ⟶ E}

theorem existsModel [B.Finite] (H : IsPullback (UnitSphere.sing m) i f ρ)
    (a : B ⟶ (vectorStages U).obj m) : Nonempty (Model ρ (a ≫ f)) := by
  obtain ⟨l,hl⟩ := finiteSupport (U := U) a
  obtain ⟨w,hw⟩ := hl l le_rfl
  exact ⟨⟨m,l,w,_,classifiedPullback (U := U) H a w hw⟩⟩

variable {y : B ⟶ Ordered.BG r} (P : Model π y) (S₀ : Model π (v ≫ J)) (Q : Model π z)

def reduction [B.Finite] {a : S₀.Maps Q} {b : Q.Maps S₀} (h : a.Inverse b) :
    Reduction π J z :=
  ⟨v,encode S₀.cart Q.into (realizeMap a),
    (encode_iff S₀.cart Q.cart _ (realize_base a)).mp (realize_fibrewise h)⟩

lemma varies [B.Finite] {a a' : S₀.Maps Q} {b b' : Q.Maps S₀}
    (h : a.Inverse b) (h' : a'.Inverse b') (e : a.Deforms a') :
    Concordant (S₀.reduction Q h) (S₀.reduction Q h') :=
  fixedConcordance (S₀.reduction Q h).good (S₀.reduction Q h').good
    (encode_homotopy S₀.cart Q.cart ((realize_deforms a a').mpr e))

theorem covers [B.Finite] {e : Comp π (v ≫ J)} (he : IsComparison e z) :
    ∃ (a : S₀.Maps Q) (b : Q.Maps S₀) (h : a.Inverse b),
      Concordant ⟨v,e,he⟩ (S₀.reduction Q h) := by
  obtain ⟨g,hg,rfl⟩ := decode S₀.cart Q.cart he
  obtain ⟨a,b,h,H⟩ := liftEquivalence g hg
  exact ⟨a,b,h,fixedConcordance he (S₀.reduction Q h).good (encode_homotopy S₀.cart Q.cart H)⟩

theorem normalForm [B.Finite] (hπ : Universal π) (l : Lift J z)
    (S : Model π (l.vector ≫ J)) :
    ∃ (a : S.Maps Q) (b : Q.Maps S) (h : a.Inverse b) (k : Lift J z),
      k.vector = l.vector ∧ Records k (S.reduction Q h) ∧
      (Quot.mk Connects l : LClasses J z) = Quot.mk _ k := by
  obtain ⟨⟨v,e,he⟩,hl⟩ := recorded hπ l
  have hv : l.vector = v := hl.1
  subst v
  obtain ⟨a,b,h,H⟩ := S.covers Q he
  obtain ⟨k,hk⟩ := represented hπ (S.reduction Q h)
  exact ⟨a,b,h,k,hk.1,hk,compatibleInv hπ hl hk H⟩

end Model
end IndexGeometry.TOP08.Difference.Comparison

namespace IndexGeometry.TOP08.Difference
open Ordered Stable Extension Whitney JointTopology.Bundles JointTopology.Bundles.Grass Charts Schubert
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000
namespace Geometry
variable {B : Base} {m : ℕ} {U : RealTower} {v : B ⟶ Stage U m}

lemma line_vector {a b : Rep U v} (h : Suspends a b) : a.vector = b.vector := by
  rcases b with ⟨n,k,b⟩
  obtain ⟨e,d,_⟩ := h
  change n = a.rank + 1 at e
  subst n
  have f : b.source = a.data.source ≫ nextMap (vectorStages U) a.rank := eq_of_heq d
  change a.data.source ≫ stageMap U _ = b.source ≫ stageMap U _
  rw [f,Category.assoc]
  exact congrArg (a.data.source ≫ ·) (colimit.w (reindex ⋙ vectorStages U)
    (homOfLE (show (ULift.up a.rank : ULift.{1} ℕ) ≤ ULift.up (a.rank+1) from Nat.le_succ _))).symm

lemma vector_step {p q : Rep U v} (h : Step p q) :
    (Quot.mk VectorRel p.vector : Vectors U B) = Quot.mk _ q.vector := by
  rcases h with ⟨n,k,a,b,rfl,rfl,e⟩ | e
  · change Quot.mk VectorRel (a.source ≫ stageMap U n) = Quot.mk _ (b.source ≫ stageMap U n)
    rcases e with e | ⟨c,lo,hi⟩
    · rw [e.1]
    apply Quot.sound
    refine ⟨⟨c.source ≫ stageMap U n,?_,?_,?_⟩⟩
    · rw [← Category.assoc,lo.1]; rfl
    · rw [← Category.assoc,hi.1]; rfl
    · apply NatTrans.ext
      funext i
      apply ConcreteCategory.hom_ext
      intro x
      exact False.elim x.1.property
  · rw [line_vector e]

def vector (q : Classes U v) : Vectors U B :=
  Quot.lift (fun a : Rep U v => Quot.mk VectorRel a.vector) (fun _ _ e => vector_step e) q

theorem vectorSpecProof : VectorSpec := by
  intro B m U v
  exact ⟨vector, fun _ => rfl⟩

lemma identityAt_eq {N M : ℕ} (w : C(↥|B|,Pl (m+3) N)) (u : C(↥|B|,Pl (m+3) M))
    (hw : ∀ x, (w x).space = spaceAt (U := U) v x)
    (hu : ∀ x, (u x).space = spaceAt (U := U) v x) :
    identityAt U v w hw = identityAt U v u hu := by
  unfold identityAt
  apply Quot.sound
  left
  refine ⟨m,le_rfl,_,_,rfl,rfl,Or.inl ⟨rfl,?_⟩⟩
  intro x z hz
  change z ∈ spaceAt (U := U) v x at hz
  change pad N (clip N z) = pad M (clip M z)
  rw [pad_clip (finite_supported (w x) (by rw [hw]; exact hz)),
      pad_clip (finite_supported (u x) (by rw [hu]; exact hz))]

end Geometry

namespace Whitney
variable {B : Base} {m N M : ℕ} {w : C(↥|B|,Pl (m+3) N)} {v : C(↥|B|,Pl (m+3) M)}

lemma repad (e : ∀ x, (w x).space = (v x).space) (x : |B|) (u : Euc ℝ N)
    (h : u ∈ normalField w x) : pad M (clip M (pad N u)) = pad N u :=
  pad_clip (finite_supported (v x) (by rw [← e]; exact h))

def padding (e : ∀ x, (w x).space = (v x).space) : FamilyMap w v where
  act _ u := clip M (pad N u)
  mem x u h := by
    change pad M (clip M (pad N u)) ∈ (v x).space
    rw [repad e x u h,← e]
    exact h
  length x u h := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← pad_square,repad e x u h,pad_square]
  scale _ _ _ _ _ := by rw [map_smul,map_smul]
  cont := (((clip (K := ℝ) M).comp (pad N)).continuous_of_finiteDimensional.comp
    continuous_snd).continuousOn

def paddingIso (e : ∀ x, (w x).space = (v x).space) : Join.LinearIdentification (padding e) where
  linear _ _ _ _ := by simp only [padding,map_add,map_smul]
  back := (padding (fun x => (e x).symm)).act
  continuous := (((clip (K := ℝ) N).comp (pad M)).continuous_of_finiteDimensional.comp continuous_snd)
  into := (padding (fun x => (e x).symm)).mem
  left x u h := by
    change clip N (pad M (clip M (pad N u))) = u
    rw [repad e x u h,clip_pad]
  right x u h := by
    change clip M (pad N (clip N (pad M u))) = u
    rw [repad (fun y => (e y).symm) x u h,clip_pad]
end Whitney

namespace Comparison
open private preOver from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension

lemma decode_homotopy {B X Y E : Base} {r : Rank} {π : E ⟶ Ordered.BG r}
    {f g : B ⟶ Ordered.BG r} {p : X ⟶ B} {q : Y ⟶ B} {i : X ⟶ E} {j : Y ⟶ E}
    (P : IsPullback p i f π) (Q : IsPullback q j g π)
    {a b : X ⟶ Y} (ha : a ≫ q = p) (hb : b ≫ q = p)
    (h : OverHomotopy (pullback.fst f π ≫ g) π (encode P j a) (encode P j b)) :
    OverHomotopy p q a b := by
  have k := preOver h P.isoPullback.hom
  rw [← Category.assoc,P.isoPullback_hom_fst,encode,encode,Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc] at k
  obtain ⟨H,h₀,h₁,w⟩ := k
  have e : (fst X Δ[1] ≫ p) ≫ g = H ≫ π := by rw [Category.assoc,w]
  refine ⟨Q.lift _ _ e, Q.hom_ext ?_ ?_, Q.hom_ext ?_ ?_,Q.lift_fst _ _ e⟩
  · rw [Category.assoc,Q.lift_fst,← Category.assoc,ι₀_fst,Category.id_comp,ha]
  · rw [Category.assoc,Q.lift_snd,h₀]
  · rw [Category.assoc,Q.lift_fst,← Category.assoc,ι₁_fst,Category.id_comp,hb]
  · rw [Category.assoc,Q.lift_snd,h₁]

end Comparison
end IndexGeometry.TOP08.Difference

namespace IndexGeometry.TOP08.Difference
open Ordered Stable Extension Whitney
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

namespace Geometry

theorem identitySpecProof : IdentitySpec := by
  intro B _ m U v
  obtain ⟨N,hN⟩ := finiteSupport (U := U) v
  obtain ⟨w,hw⟩ := hN N le_rfl
  exact ⟨identityAt U v w hw,fun u hu => identityAt_eq u w hu hw⟩

def identity {B : Base} [B.Finite] {m : ℕ} (U : RealTower) (v : B ⟶ Stage U m) :
    Classes U v := (identitySpecProof U v).choose

lemma identity_isIdentity {B : Base} [B.Finite] {m : ℕ} (U : RealTower) (v : B ⟶ Stage U m) :
    IsIdentity (identity U v) := by
  obtain ⟨N,hN⟩ := finiteSupport (U := U) v
  obtain ⟨w,hw⟩ := hN N le_rfl
  exact ⟨N,w,hw,(identitySpecProof U v).choose_spec w hw⟩

end Geometry
namespace Comparison

theorem encodeSpecProof : EncodeSpec := by
  intro B X Y E r π f g p q i j P Q a ha
  exact encode_iff P Q a ha

theorem reflectionSpecProof : ReflectionSpec := by
  intro B E _ r π y z P Q a b
  rw [← realize_deforms]
  exact ⟨decode_homotopy P.cart Q.cart (realize_base a) (realize_base b),
    encode_homotopy P.cart Q.cart⟩

theorem normalSpecProof : NormalSpec := by
  intro B E V _ r π J z hπ l S Q
  obtain ⟨a,b,h,k,hv,e,d⟩ := Model.normalForm Q hπ l S
  exact ⟨a,b,h,(S.reduction Q h).good,k,hv,(records_iff _ _).mp e,d⟩

end Comparison

namespace Whitney
theorem complementSpecProof : ComplementSpec := @evenComplement

theorem pullbackSpecProof : PullbackSpec := by
  intro X E U m N π f i H v w hw
  exact classifiedPullback (U := U) H v w hw

theorem supportSpecProof : SupportSpec := by
  intro X _ U m v
  exact finiteSupport (U := U) v

theorem paddingSpecProof : PaddingSpec := by
  intro B m N M w v e
  exact ⟨padding e,paddingIso e,(paddingIso e).isInverse,repad e⟩

theorem sphereSpecPropProof : SphereSpecProp := by
  intro B _ m N w
  exact spherical w

theorem deformSpecProof : DeformSpec := by
  intro B _ m n N M w v a b
  exact realize_deforms a b

theorem liftSpecProof : LiftSpec := by
  intro B _ m n N M w v g h
  exact liftEquivalence g h

end Whitney
namespace Sampling
theorem samplingSpecProof : SamplingSpec := by
  intro B _ E F p q n hp hq
  exact ⟨onto hp hq,faithful hp hq⟩
end Sampling
namespace Join
theorem cancellationSpecProof : CancellationSpec := by
  intro B _ E F _ _ _ _ V _ _ _ S T N h
  exact ⟨⟨lastIdentification S h⟩,⟨signedIdentification S h⟩,
    ⟨trivialization h,fun _ _ hf => subtractInverse h hf⟩,
    fun g => cancelLast_act g N,cancelFirst⟩
end Join
end IndexGeometry.TOP08.Difference

namespace IndexGeometry.TOP08.Difference
open Ordered Stable Extension Whitney
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

/-- A change of finite supports commutes strictly with the map into the
universal sphere, including after sampling on the linear simplices. -/
lemma Whitney.padding_into {B E : Base} {m N M : ℕ}
    (t : |B| ⟶ PlaneSpace m) (i : TopCat.toSSet.obj (UnitSphere.Total m) ⟶ E)
    {w : C(↥|B|,Pl (m+3) N)} {v : C(↥|B|,Pl (m+3) M)}
    (hw : ∀ x, (w x).space = (t x).down.space)
    (hv : ∀ x, (v x).space = (t x).down.space)
    (e : ∀ x, (w x).space = (v x).space) :
    realizeMap (padding e) ≫ ((SphereSpec.ev (projection v) ≫
      TopCat.toSSet.map (sphereMap t v hv)) ≫ i) =
      (SphereSpec.ev (projection w) ≫ TopCat.toSSet.map (sphereMap t w hw)) ≫ i := by
  let f := TopCat.ofHom (X := SphereTotal w) (Y := SphereTotal v) (padding e).onUnit
  have h : f ≫ sphereMap t v hv = sphereMap t w hw := by
    apply ConcreteCategory.hom_ext
    intro p
    exact ULift.ext (Subtype.ext (Prod.ext rfl (repad e _ _ p.property.1)))
  unfold realizeMap
  rw [← Category.assoc,← Category.assoc,Sampling.sample_ev]
  apply congrArg (· ≫ i)
  rw [Category.assoc,← TopCat.toSSet.map_comp]
  exact congrArg (fun g => SphereSpec.ev (projection w) ≫ TopCat.toSSet.map g) h

namespace Comparison
/-- Pre- and postcomposition by changes of model leaves the encoded map
unchanged. The two commutativities with the structure maps are essential. -/
lemma encode_change {B E : Base} {r : Rank} {π : E ⟶ Ordered.BG r}
    {y z : B ⟶ Ordered.BG r} (P P' : Model π y) (Q Q' : Model π z)
    (u : P'.Maps P) (v : Q.Maps Q') (a : P.Maps Q)
    (hu : realizeMap u ≫ P.into = P'.into) (hv : realizeMap v ≫ Q'.into = Q.into) :
    encode P'.cart Q'.into (realizeMap (v.comp (a.comp u))) =
      encode P.cart Q.into (realizeMap a) := by
  have h : P'.cart.isoPullback.inv ≫ realizeMap u = P.cart.isoPullback.inv := by
    apply P.cart.hom_ext
    · rw [Category.assoc,realize_base,P'.cart.isoPullback_inv_fst,P.cart.isoPullback_inv_fst]
    · rw [Category.assoc,hu,P'.cart.isoPullback_inv_snd,P.cart.isoPullback_inv_snd]
  rw [encode,encode,← realize_comp,← realize_comp,Category.assoc (realizeMap u),
    Category.assoc (realizeMap u),Category.assoc (realizeMap a),hv,← Category.assoc,h]

lemma reflect_change {B E : Base} [B.Finite] {r : Rank} {π : E ⟶ Ordered.BG r}
    {y z : B ⟶ Ordered.BG r} (P P' : Model π y) (Q Q' : Model π z)
    (u : P'.Maps P) (v : Q.Maps Q') (a : P.Maps Q) (b : P'.Maps Q')
    (hu : realizeMap u ≫ P.into = P'.into) (hv : realizeMap v ≫ Q'.into = Q.into) :
    OverHomotopy (pullback.fst y π ≫ z) π
      (encode P.cart Q.into (realizeMap a)) (encode P'.cart Q'.into (realizeMap b)) ↔
      (v.comp (a.comp u)).Deforms b := by
  rw [← encode_change P P' Q Q' u v a hu hv]
  exact reflectionSpecProof P' Q' _ _

end Comparison
end IndexGeometry.TOP08.Difference

namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension Whitney Comparison
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000
variable {B E : Base} {m : ℕ} {U : RealTower}
  {π : E ⟶ sphereStage m} {f : Stage U m ⟶ sphereStage m}
  {i : TopCat.toSSet.obj (UnitSphere.Total m) ⟶ E}

def modelAt (H : IsPullback (UnitSphere.sing m) i f π) (v : B ⟶ Stage U m)
    {N : ℕ} (w : C(↥|B|,Pl (m+3) N)) (hw : ∀ x, (w x).space = spaceAt (U := U) v x) :
    Comparison.Model π (v ≫ f) :=
  ⟨m,N,w,_,classifiedPullback (U := U) H v w hw⟩

variable [B.Finite] {y : B ⟶ Stage U m}

def Pair.reduction (H : IsPullback (UnitSphere.sing m) i f π) (a : Pair U y) :
    Reduction π f (y ≫ f) :=
  (modelAt (U := U) H a.source a.left a.src).reduction (modelAt (U := U) H y a.right a.dst)
    (a := a.map) (b := a.equiv.choose) a.equiv.choose_spec

/-- Unshifted stage normal form on a finite base, in particular on a finite prism.
Both finite supports are chosen for the specified classifying maps. -/
theorem stageNormalForm (H : IsPullback (UnitSphere.sing m) i f π) (hπ : Universal π)
    (l : Lift f (y ≫ f)) :
    ∃ (a : Pair U y) (k : Lift f (y ≫ f)), a.source = l.vector ∧
      Records k (a.reduction H) ∧ (Quot.mk Connects l : LClasses f (y ≫ f)) = Quot.mk _ k := by
  obtain ⟨N,hN⟩ := finiteSupport (U := U) l.vector
  obtain ⟨w,hw⟩ := hN N le_rfl
  obtain ⟨M,hM⟩ := finiteSupport (U := U) y
  obtain ⟨v,hv⟩ := hM M le_rfl
  obtain ⟨a,b,h,k,_,e,d⟩ := Comparison.Model.normalForm
    (modelAt (U := U) H y v hv) hπ l (modelAt (U := U) H l.vector w hw)
  exact ⟨⟨l.vector,N,M,w,v,hw,hv,a,⟨b,h⟩⟩,k,rfl,e,d⟩

end IndexGeometry.TOP08.Difference.Geometry
