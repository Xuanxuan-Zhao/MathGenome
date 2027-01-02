import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamFundamental
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamFrames
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamNormalGlue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collars
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LocalCoefficients
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MatchSeam
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.VectorPaths

noncomputable section
open unitInterval CategoryTheory
open scoped ContinuousMap
namespace IndexGeometry.TOP08.MatchSeam
open SeamSpec VectorSpec
set_option maxHeartbeats 800000
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma fullPath (e : X ≃ₕ Y) (a b : X) (p : Path (e a) (e b)) :
    ∃ q : Path a b, p.Homotopic (q.map e.toFun.continuous) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  let A : FundamentalGroupoid X := ⟨a⟩
  let B : FundamentalGroupoid X := ⟨b⟩
  let m : E.functor.obj A ⟶ E.functor.obj B := Path.Homotopic.Quotient.mk p
  obtain ⟨q,hq⟩ := Path.Homotopic.Quotient.mk_surjective
    (E.functor.preimage m : Path.Homotopic.Quotient a b)
  refine ⟨q, Path.Homotopic.Quotient.exact ?_⟩
  change m = E.functor.map (X := A) (Y := B) (Path.Homotopic.Quotient.mk q)
  rw [hq]
  exact (E.functor.map_preimage m).symm

lemma pullHomotopy [LocallyCompactSpace X] {f : C(X,X)}
    (h : f.Homotopic (ContinuousMap.id X)) :
    ((pull (Z := Z) f)).Homotopic (ContinuousMap.id C(X,Z)) := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun z => z.2.comp (H.curry z.1)
    continuous_toFun := continuous_snd.compCM (H.curry.continuous.comp continuous_fst)
    map_zero_left := fun a => ContinuousMap.ext fun x => congrArg a (H.apply_zero x)
    map_one_left := fun a => ContinuousMap.ext fun x => congrArg a (H.apply_one x) }⟩

theorem descent : SeamSpec.descent := by
  intro X Y Z _ _ _ _ _ e g h a b p
  let E : C(Y,Z) ≃ₕ C(X,Z) :=
    ⟨pull e.toFun, pull e.invFun, pullHomotopy e.right_inv, pullHomotopy e.left_inv⟩
  let k := h.map (track b).continuous
  obtain ⟨q,hq⟩ := fullPath E a b (p.trans k.symm)
  refine ⟨q, Path.Homotopic.trans ?_ (hq.hcomp (.refl k))⟩
  exact (Path.Homotopic.symm ⟨Path.Homotopy.transRefl p⟩).trans
    (((Path.Homotopic.refl p).hcomp ⟨Path.Homotopy.reflSymmTrans k⟩).trans
      (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc p k.symm k⟩))

theorem matching : SeamSpec.matching := by
  intro X Y _ _ _ _ _ e g h W a b l r hl hr
  obtain ⟨c,f,hc,c₀,c₁,_⟩ := VectorPaths.realization W ∅ isClosed_empty l r
    (fun _ hx => hx.elim)
  have f₀ (x) : f (0,x) = a (e x) := by
    apply VectorPaths.planeEq
    rw [← hc,c₀,hl]
  have f₁ (x) : f (1,x) = b (g x) := by
    apply VectorPaths.planeEq
    rw [← hc,c₁,hr]
  let p : Path (a.comp e.toFun) (b.comp g) :=
    ⟨f.curry, ContinuousMap.ext f₀, ContinuousMap.ext f₁⟩
  obtain ⟨q,⟨H⟩⟩ := descent e h a b p
  let F := (route e h q).toContinuousMap.uncurry
  have F₀ (x) : F (0,x) = a (e x) := congrArg (fun k : C(X,G W) => k x) (route e h q).source
  have F₁ (x) : F (1,x) = b (g x) := congrArg (fun k : C(X,G W) => k x) (route e h q).target
  obtain ⟨u,hu,u₀,_⟩ := VectorPaths.lifting W F l (fun x => by rw [F₀,hl])
  obtain ⟨v,v₀,v₁,hv,_⟩ := (VectorPaths.comparison W ∅ isClosed_empty u c F f hu hc
    (fun x => (u₀ x).trans (c₀ x).symm) (fun x => (F₁ x).trans (f₁ x).symm)
    (fun _ _ hx => hx.elim)).mpr
      ⟨H.symm.toHomotopy.toContinuousMap.uncurry,
        fun t x => congrArg (fun k : C(X,G W) => k x) (H.symm.apply_zero t),
        fun t x => congrArg (fun k : C(X,G W) => k x) (H.symm.apply_one t),
        fun s x => (congrArg (fun k : C(X,G W) => k x) (Path.Homotopy.source H.symm s)).trans
          (F₀ x).symm,
        fun s x => (congrArg (fun k : C(X,G W) => k x) (Path.Homotopy.target H.symm s)).trans
          (F₁ x).symm, fun _ _ _ hx => hx.elim⟩
  exact ⟨q,u,v,u₀,hu,v₀,fun t x => by rw [hv,F₁],fun x => (v₁ x).trans (c₁ x)⟩

end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open P202Specs.SingularChains LocalSpec.Singular LocalCoefficients.Singular PDSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

lemma relativeNull {T : TopCat.{0}} {B : Set T} {n : ℕ}
    (r : T ⟶ TopCat.of B) (H : TopCat.Homotopy (r ≫ inclusion B) (𝟙 T))
    (z : Chains ℤ T (n+1)) (hz : boundary ℤ ℤ T n z = 0) :
    π T B (n+1) z ∈ LinearMap.range (diff T B (n+1)) := by
  let h := P202.PrismHomotopy.chainPrism ℤ ℤ H
  have k := h.comm (n+1)
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)] at k
  simp only [P202.SingularChains.chainMap_id,P202.SingularChains.chainMap_comp] at k
  have eq := congrArg (fun g => g z) k
  change z = (h.hom n (n+1)).hom (boundary ℤ ℤ T n z) +
    boundary ℤ ℤ T (n+1) ((h.hom (n+1) (n+2)).hom z) +
    ((chainMap ℤ ℤ (inclusion B)).f (n+1)).hom (((chainMap ℤ ℤ r).f (n+1)).hom z) at eq
  rw [hz,map_zero,zero_add] at eq
  refine ⟨π T B (n+2) ((h.hom (n+1) (n+2)).hom z),?_⟩
  have e := congrArg (π T B (n+1)) eq
  have van : π T B (n+1)
      (((chainMap ℤ ℤ (inclusion B)).f (n+1)).hom (((chainMap ℤ ℤ r).f (n+1)).hom z)) = 0 :=
    π_inclusion (Set.Subset.rfl : B ⊆ B) _
  rw [map_add,van,add_zero] at e
  rw [diff_π]
  exact e.symm

theorem degree : SeamSpec.degree := by
  intro X A Y _ n T B f hf c d
  rintro ⟨w,hw,hz⟩
  let r : T ⟶ TopCat.of B := TopCat.ofHom
    ⟨fun p => ⟨(p.1,0),Or.inl rfl⟩, by fun_prop⟩
  let H : TopCat.Homotopy (r ≫ inclusion B) (𝟙 T) := {
    toFun := fun p => (p.2.1,p.1 * p.2.2)
    continuous_toFun := show Continuous (fun p : I × (Y × I) => (p.2.1,p.1 * p.2.2)) by fun_prop
    map_zero_left := fun p => Prod.ext rfl (zero_mul p.2)
    map_one_left := fun p => Prod.ext rfl (one_mul p.2) }
  have h := relativeNull r H _ hz
  rw [map_sub,hw,sub_zero] at h
  let u : Chains ℤ T (n+1) := ((chainMap ℤ ℤ f).f (n+1)).hom c.val
  have hu : u ∈ cycles B (n+1) := by
    change π T B n (boundary ℤ ℤ T n u) = 0
    have hc : π X A n (boundary ℤ ℤ X n c.val) = 0 := c.property
    have comm : boundary ℤ ℤ T n u = ((chainMap ℤ ℤ f).f n).hom (boundary ℤ ℤ X n c.val) :=
      congrArg (fun g => g c.val) ((chainMap ℤ ℤ f).comm (n+1) n)
    rw [comm,← push_π f hf,hc,map_zero]
  refine ⟨hf,c,⟨u,hu⟩,rfl,?_,rfl⟩
  apply (Submodule.Quotient.eq _).mpr
  exact h
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open SeamSpec VectorSpec
set_option maxHeartbeats 900000

theorem collar : SeamSpec.collar := by
  intro X Y _ _ _ _ _ e g h W a b l r hl hr
  obtain ⟨q,u,v,u₀,hu,v₀,hv,v₁⟩ := matching e h W a b l r hl hr
  let U : C(I × W.Total, ℕ → ℝ) := ⟨_,VectorPaths.fc u⟩
  let V : C(I × W.Total, ℕ → ℝ) := ⟨_,VectorPaths.fc v⟩
  let F : (U.curry 0).Homotopy (U.curry 1) := ⟨U,fun _ => rfl,fun _ => rfl⟩
  let K : (U.curry 1).Homotopy (V.curry 1) :=
    ⟨V,fun p => DFunLike.congr_fun (v₀ p.1) p.2,fun _ => rfl⟩
  let j : Maps W I := fun t =>
    if h : (t : ℝ) ≤ 1 / 2 then
      u.j ⟨2 * t, (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,h⟩⟩
    else v.j ⟨2 * t - 1,two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le,t.2.2⟩⟩
  have hj (t : I) (x) (w : W.E x) : j t x w = F.trans K (t,⟨x,w⟩) := by
    rw [ContinuousMap.Homotopy.trans_apply]
    dsimp only [j]
    split <;> rfl
  have cj : Continuous (fun p : I × W.Total => j p.1 p.2.1 p.2.2) := by
    simp_rw [hj]
    exact (F.trans K).continuous
  obtain ⟨m,hm⟩ := u.valid.2.2
  obtain ⟨n,hn⟩ := v.valid.2.2
  have val : ValidOn W Set.univ j := by
    refine ⟨cj.continuousOn,?_,max m n,?_⟩
    · intro t x _
      dsimp only [j]
      split
      · exact u.valid.2.1 _ x trivial
      · exact v.valid.2.1 _ x trivial
    · intro t x _ w i hi
      dsimp only [j]
      split
      · exact hm _ x trivial w i ((le_max_left _ _).trans hi)
      · exact hn _ x trivial w i ((le_max_right _ _).trans hi)
  refine ⟨q,⟨j,val⟩,?_,?_,?_⟩
  · intro x
    apply LinearMap.ext
    intro w
    exact (hj 0 x w).trans (((F.trans K).apply_zero ⟨x,w⟩).trans
      (DFunLike.congr_fun (u₀ x) w))
  · intro x
    apply LinearMap.ext
    intro w
    exact (hj 1 x w).trans (((F.trans K).apply_one ⟨x,w⟩).trans
      (DFunLike.congr_fun (v₁ x) w))
  · intro t x
    rw [Path.trans_apply]
    dsimp only [j]
    split
    · exact hu _ x
    · exact hv _ x
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open JointTopology JointTopology.Bundles SeamSpec VectorSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma coordinates (A : JointTopology.VBundle ℝ Y) [CompactSpace Y] [T2Space Y] :
    ∃ (a : Family A Unit) (f : C(Y,G A)), ∀ y, LinearMap.range (a.j () y) = (f y).space := by
  obtain ⟨a,f,ha,_⟩ := VectorPaths.extension (P := Unit) A ∅ isClosed_empty
    (fun _ _ => 0) ⟨by simp,fun _ _ h => h.elim,0,fun _ _ h => h.elim⟩
  exact ⟨a,⟨fun y => f ((),y),f.continuous.comp (continuous_const.prodMk continuous_id)⟩,ha ()⟩

def along {P : Type} [TopologicalSpace P] {A : JointTopology.VBundle ℝ Y}
    (a : Family A P) (f : C(X,Y)) (t : C(X,P)) : Family (A.pullback f) Unit where
  j _ x := a.j (t x) (f x)
  valid := by
    obtain ⟨n,hn⟩ := a.valid.2.2
    exact ⟨((VectorPaths.fc a).comp (((t.continuous.comp
      (Operations.base_cont A f)).prodMk (Operations.lift_cont A f)).comp
        continuous_snd)).continuousOn,fun _ x _ => a.valid.2.1 _ _ trivial,
      n,fun _ x _ => hn _ _ trivial⟩

lemma fromEnd {A : JointTopology.VBundle ℝ Y} {W : JointTopology.VBundle ℝ X}
    (a : Family A Unit) (f : C(X,Y)) (l : W.Iso (A.pullback f)) :
    ∃ k : Family W Unit, (∀ x v, k.j () x v = a.j () (f x) (l.equiv x v)) ∧
      ∀ x, LinearMap.range (k.j () x) = LinearMap.range (a.j () (f x)) := by
  obtain ⟨k,hk,hr⟩ := VectorPaths.compose W _ (along a f (.const X ())) (fun _ => l)
    (l.continuous.comp continuous_snd)
  exact ⟨k,hk (),hr ()⟩

lemma startEnd {A : JointTopology.VBundle ℝ Y} (a : Family A I)
    {t s : I} {x y : Y} (ht : t = s) (hx : x = y) (v : A.E x) (w : A.E y)
    (h : a.j t x v = a.j s y w) :
    (⟨x,v⟩ : A.Total) = ⟨y,w⟩ := by
  subst s y
  rw [a.valid.2.1 t x trivial h]

open JointTopology.Bundles.Grass
lemma modelAt (A : JointTopology.VBundle ℝ Y) [CompactSpace Y] [T2Space Y]
    (n : ℕ) (hn : n = A.rank) :
    ∃ (a : Family A Unit) (f : C(Y,Plane ℝ n ⊤)),
      ∀ y, LinearMap.range (a.j () y) = (f y).space := by
  subst n
  exact coordinates A

lemma backwardLift (B : JointTopology.VBundle ℝ Y) [CompactSpace Y] [T2Space Y]
    (n : ℕ) (hn : n = B.rank)
    (Q : C(I × Y,Plane ℝ n ⊤)) (b : Family B Unit)
    (hb : ∀ y, LinearMap.range (b.j () y) = (Q (1,y)).space) :
    ∃ a : Family B I, (∀ t y, LinearMap.range (a.j t y) = (Q (t,y)).space) ∧
      ∀ y, a.j 1 y = b.j () y := by
  subst n
  let F : C(Y × I,G B) := ⟨fun z => Q (z.2,z.1),Q.continuous.comp continuous_swap⟩
  obtain ⟨a,ha,k⟩ := VectorPaths.liftFamily F (P := I) Prod.snd continuous_snd
    (fun _ => 1) id continuous_const continuous_id
    (VectorPaths.reparam b (fun _ => ()) continuous_const) (fun _ y => hb y)
  exact ⟨a,ha,fun y => k 1 y (.inl rfl)⟩

def early {Z : Type} [TopologicalSpace Z] {a b : Z} (q : Path a b) : Path a b :=
  (q.trans (Path.refl b)).trans (Path.refl b)

lemma sync [LocallyCompactSpace Y] {Z : Type} [TopologicalSpace Z]
    (e : X ≃ₕ Y) {g : C(X,Y)} (h : Path e.toFun g)
    {a b : C(Y,Z)} (q : Path a b) (t : I) (x : X) :
    ((route e h q).trans (Path.refl (b.comp g))) t x =
      early q t (delay h t x) := by
  unfold route early delay
  simp only [Path.trans_apply]
  split
  · split <;> rfl
  · rfl

lemma rankAt {A : JointTopology.VBundle ℝ Y} {W : JointTopology.VBundle ℝ X}
    {f : C(X,Y)} (l : W.Iso (A.pullback f)) (x : X) : W.rank = A.rank :=
  (VectorBundle.finrank_eq ℝ W.F W.E x).symm.trans
    ((l.equiv x).finrank_eq.trans (VectorBundle.finrank_eq ℝ A.F A.E (f x)))

def emptyIso [IsEmpty X] (V W : JointTopology.VBundle ℝ X) : V.Iso W :=
  ⟨fun x => isEmptyElim x,continuous_of_const fun p => False.elim (IsEmpty.false p.1),
    continuous_of_const fun p => False.elim (IsEmpty.false p.1)⟩

theorem transition : SeamSpec.transition := by
  intro X Y _ _ _ _ _ _ e g h W A B l r
  cases isEmpty_or_nonempty X with
  | inl emp =>
    have : IsEmpty Y := ⟨fun y => emp.false (e.invFun y)⟩
    exact ⟨emptyIso A B,emptyIso _ _,fun x => isEmptyElim x,fun x => isEmptyElim x⟩
  | inr ne =>
    obtain ⟨x₀⟩ := ne
    obtain ⟨i,a,ha⟩ := modelAt A W.rank (rankAt l x₀)
    obtain ⟨j,b,hb⟩ := modelAt B W.rank (rankAt r x₀)
    obtain ⟨L,hL,hl⟩ := fromEnd i e.toFun l
    obtain ⟨R,hR,hr⟩ := fromEnd j g r
    obtain ⟨q,c,c₀,c₁,hc⟩ := collar e h W a b L R
      (fun x => (hl x).trans (ha _)) (fun x => (hr x).trans (hb _))
    let Q := (early q).toContinuousMap.uncurry
    have Q₀ (y) : Q (0,y) = a y := congrArg (fun f : C(Y,G W) => f y) (early q).source
    have Q₁ (y) : Q (1,y) = b y := congrArg (fun f : C(Y,G W) => f y) (early q).target
    obtain ⟨k,hk,k₁⟩ := backwardLift B W.rank (rankAt r x₀) Q j
      (fun y => by rw [Q₁,hb])
    obtain ⟨d,hd,_,_⟩ := VectorPaths.identification A B i
      (VectorPaths.reparam k (fun _ : Unit => 0) continuous_const) (by
        rintro ⟨⟩ y
        change LinearMap.range (i.j () y) = LinearMap.range (k.j 0 y)
        rw [ha,hk,Q₀])
    let T : C(I × X,I) := ⟨Prod.fst,continuous_fst⟩
    obtain ⟨u,hu,_,_⟩ := VectorPaths.identification _ _
      (along c (projection X) T) (along k (sweep h) T) (by
        rintro _ ⟨t,x⟩
        change LinearMap.range (c.j t x) = LinearMap.range (k.j t (sweep h (t,x)))
        rw [hc,hk,sync]
        rfl)
    have eq (t : I) (x : X) (v : W.E x) :
        k.j t (sweep h (t,x)) ((u ()).equiv (t,x) v) = c.j t x v :=
      hu () (t,x) v
    refine ⟨d (),u (),?_,?_⟩
    · intro x v
      apply startEnd k (t := 0) rfl (congrArg (fun f : C(X,Y) => f x) (delay h).source)
      refine (eq 0 x v).trans ?_
      rw [c₀,hL]
      exact (hd () (e x) (l.equiv x v)).symm
    · intro x v
      apply startEnd k (t := 1) rfl (congrArg (fun f : C(X,Y) => f x) (delay h).target)
      refine (eq 1 x v).trans ?_
      rw [c₁,hR,k₁]
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open JointTopology JointTopology.Bundles JointTopology.Grid TOP05 TOP05.PlaneBundle
open TOP05.Transport Bundle SeamSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B : JointTopology.VBundle ℝ Y}

lemma sameSign (o : FrameOrientation B) {x y : Y} (hx : x = y)
    (a : B.F ≃ₗ[ℝ] B.E x) (b : B.F ≃ₗ[ℝ] B.E y)
    (h : ∀ v, (⟨x,a v⟩ : B.Total) = ⟨y,b v⟩) :
    Positive o x a ↔ Positive o y b := by
  subst y
  have eq : a = b := by
    ext v
    exact (Bundle.TotalSpace.mk_injective _) (h v)
  rw [eq]

lemma preserveAlong [CompactSpace Y] [T2Space Y] (a : FrameOrientation A)
    (b : FrameOrientation B) (d : A.Iso B) (m : B.F ≃ₗ[ℝ] A.F)
    (p : C(I,Y))
    (h : ∀ f : A.F ≃ₗ[ℝ] A.E (p 0), Positive a (p 0) f ↔
      Positive b (p 0) ((m.trans f).trans (d.equiv (p 0))))
    (f : A.F ≃ₗ[ℝ] A.E (p 1)) :
    Positive a (p 1) f ↔ Positive b (p 1) ((m.trans f).trans (d.equiv (p 1))) := by
  let c := trivializationAt A.F A.E
  have num : NumerableBy (fun U => ∃ e : Trivialization A.F A.proj,
      e.IsLinear ℝ ∧ U ⊆ e.baseSet) :=
    ⟨_,fun x => (c x).baseSet,paracompactNumerable _
      (fun x => (c x).open_baseSet) (fun x => ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩),
      fun x => ⟨c x,inferInstance,Set.Subset.rfl⟩⟩
  let H : C(Unit × I,Y) := ⟨fun z => p z.2,p.continuous.comp continuous_snd⟩
  obtain ⟨T⟩ := ((Covering.vector.{0,0} A num).1.1 H).1
  let L (t : I) : A.E (p 1) ≃ₗ[ℝ] A.E (p t) :=
    { toEquiv := (T.move () 1 t).toEquiv
      map_add' := fun v w => T.respects () 1 t none v w
      map_smul' := fun r v => T.respects () 1 t (some ⟨r⟩) v v }
  let F := fun t => f.trans (L t)
  have cf (v) : Continuous fun t => (⟨p t,F t v⟩ : A.Total) :=
    T.joint (fun _ => ()) (fun _ => 1) id (fun _ => f v)
      continuous_const continuous_const continuous_id continuous_const
  have ha := frame_constant a p p.continuous F cf 1
  have hb := frame_constant b p p.continuous (fun t => (m.trans (F t)).trans (d.equiv (p t)))
    (fun v => d.continuous.comp (cf (m v))) 1
  have e : F 1 = f := LinearEquiv.ext fun v => T.same () 1 (f v)
  rw [← e]
  exact ha.trans ((h (F 0)).trans hb.symm)

theorem orientedTransition : SeamSpec.orientedTransition := by
  intro X Y _ _ _ _ _ _ e g h W A B l r a b m compat
  obtain ⟨d,u,hu,hv⟩ := transition e h W A B l r
  have signs (t : I) (x : X) (f : A.F ≃ₗ[ℝ] W.E x) :
      Positive a (e x) (f.trans (l.equiv x)) ↔
      Positive b (sweep h (t,x)) ((m.trans f).trans (u.equiv (t,x))) := by
    let z : I → Y := fun s => sweep h (s,x)
    let F : ∀ s : I, B.F ≃ₗ[ℝ] B.E (z s) :=
      fun s => (m.trans f).trans (u.equiv (s,x))
    have cz : Continuous z := (sweep h).continuous.comp (continuous_id.prodMk continuous_const)
    have cF (v : B.F) : Continuous fun s => (⟨z s,F s v⟩ : B.Total) := by
      apply (Operations.lift_cont B (sweep h)).comp
        (f := fun s : I => (⟨(s,x),u.equiv (s,x) (f (m v))⟩ : (B.pullback (sweep h)).Total))
      apply u.continuous.comp (f := fun s : I =>
        (⟨(s,x),f (m v)⟩ : (W.pullback (projection X)).Total))
      apply (inducing_pullbackTotalSpaceEmbedding W.F W.E (projection X)).continuous_iff.mpr
      exact (continuous_id.prodMk continuous_const).prodMk
        (continuous_const (y := (⟨x,f (m v)⟩ : W.Total)))
    have last : Positive b (z 1) (F 1) ↔ Positive b (g x) ((m.trans f).trans (r.equiv x)) :=
      sameSign b (congrArg (fun k : C(X,Y) => k x) (delay h).target) _ _
        (fun v => hv x (f (m v)))
    exact (compat x f).trans (last.symm.trans ((frame_constant b z cz F cF 1).trans
      (frame_constant b z cz F cF t).symm))
  refine ⟨d,u,hu,hv,?_,signs⟩
  let P := fun y => ∀ f : A.F ≃ₗ[ℝ] A.E y, Positive a y f ↔
    Positive b y ((m.trans f).trans (d.equiv y))
  have init (x : X) : P (e x) := by
    intro f
    let k := f.trans (l.equiv x).symm
    have hk : k.trans (l.equiv x) = f :=
      LinearEquiv.ext fun v => (l.equiv x).apply_symm_apply (f v)
    have s := signs 0 x k
    rw [hk] at s
    refine s.trans (sameSign b (congrArg (fun i : C(X,Y) => i x) (delay h).source) _ _ ?_)
    intro v
    refine (hu x (k (m v))).trans ?_
    exact congrArg (fun w => (⟨e x,d.equiv (e x) w⟩ : B.Total))
      ((l.equiv x).apply_symm_apply (f (m v)))
  obtain ⟨H⟩ := e.right_inv
  intro y
  let p : C(I,Y) := ⟨fun t => H (t,y),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hp : P (p 0) := (show p 0 = e (e.invFun y) from H.apply_zero y).symm ▸ init (e.invFun y)
  have he : P (p 1) := preserveAlong a b d m p hp
  exact (show p 1 = y from H.apply_one y) ▸ he
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open P202Specs.SingularChains LocalSpec.Singular LocalCoefficients.Singular PDSpec
open P202Specs.RelativeSingularChains P202Specs.PrismHomotopy
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {X Y : TopCat.{0}} {A : Set X} {B : Set Y} {n : ℕ}

def imageCycle (f : X ⟶ Y) (hf : Set.MapsTo f A B) (a : cycles A (n+1)) :
    cycles B (n+1) := by
  refine ⟨((chainMap ℤ ℤ f).f (n+1)).hom a.val,?_⟩
  have ha : π X A n (boundary ℤ ℤ X n a.val) = 0 := a.property
  have comm : boundary ℤ ℤ Y n (((chainMap ℤ ℤ f).f (n+1)).hom a.val) =
      ((chainMap ℤ ℤ f).f n).hom (boundary ℤ ℤ X n a.val) :=
    congrArg (fun g => g a.val) ((chainMap ℤ ℤ f).comm (n+1) n)
  change π Y B n (boundary ℤ ℤ Y n _) = 0
  rw [comm,← push_π f hf,ha,map_zero]

lemma imageClass (f : X ⟶ Y) (hf : Set.MapsTo f A B) (a b : cycles A (n+1))
    (h : cls a = cls b) : cls (imageCycle f hf a) = cls (imageCycle f hf b) := by
  have hb : π X A (n+1) (a.val - b.val) ∈ LinearMap.range (diff X A (n+1)) :=
    (Submodule.Quotient.eq _).mp h
  obtain ⟨z,hz⟩ := hb
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨push f hf (n+2) z,?_⟩
  change diff Y B (n+1) _ = π Y B (n+1)
    (((chainMap ℤ ℤ f).f (n+1)).hom a.val - ((chainMap ℤ ℤ f).f (n+1)).hom b.val)
  rw [← map_sub,← push_π f hf,← hz]
  exact congrArg (fun g => g z) ((relativeMap (chainFunctor ℤ ℤ)
    (show (⟨X,A⟩ : Pair) ⟶ (⟨Y,B⟩ : Pair) from ⟨f,hf⟩)).comm (n+2) (n+1))

lemma imagePrism {f g : X ⟶ Y} (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B)
    (H : TopCat.Homotopy f g) (hH : ∀ t x, x ∈ A → H (t,x) ∈ B)
    (a : cycles A (n+1)) : cls (imageCycle g hg a) = cls (imageCycle f hf a) := by
  let h := P202.PrismHomotopy.chainPrism ℤ ℤ H
  let K : PairHomotopy
      (show (⟨X,A⟩ : Pair) ⟶ (⟨Y,B⟩ : Pair) from ⟨f,hf⟩) ⟨g,hg⟩ :=
    ⟨H,fun t x => hH t x.val x.property⟩
  have ha : boundary ℤ ℤ X n a.val ∈ (π X A n).ker := a.property
  rw [π_ker] at ha
  obtain ⟨v,hv⟩ := ha
  have vanish : π Y B (n+1) ((h.hom n (n+1)).hom (boundary ℤ ℤ X n a.val)) = 0 := by
    rw [← hv]
    have e := congrArg (fun k => k v)
      (P202.PrismHomotopy.chainPrism_subspace ℤ ℤ K n (n+1))
    exact (congrArg (π Y B (n+1)) e).trans (π_inclusion (Set.Subset.rfl : B ⊆ B) _)
  have k := h.comm (n+1)
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)] at k
  have eq := congrArg (fun u => u a.val) k
  change ((chainMap ℤ ℤ g).f (n+1)).hom a.val =
    (h.hom n (n+1)).hom (boundary ℤ ℤ X n a.val) +
    boundary ℤ ℤ Y (n+1) ((h.hom (n+1) (n+2)).hom a.val) +
    ((chainMap ℤ ℤ f).f (n+1)).hom a.val at eq
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨π Y B (n+2) ((h.hom (n+1) (n+2)).hom a.val),?_⟩
  change diff Y B (n+1) _ = π Y B (n+1)
    (((chainMap ℤ ℤ g).f (n+1)).hom a.val - ((chainMap ℤ ℤ f).f (n+1)).hom a.val)
  rw [eq,add_sub_cancel_right,map_add,vanish,zero_add,diff_π]

theorem degreeByRestriction : SeamSpec.degreeByRestriction := by
  intro X W T A D E B n i f F G hi hED hG he H hH a c d
  rintro ⟨hf,a',d',ha',hd',had⟩ ⟨u,v,hu,hv,huv⟩
  have hF : Set.MapsTo F E B := by
    intro x hx
    simpa only [H.apply_one] using hH 1 x hx
  have hGE : Set.MapsTo G E B := fun _ hx => hG (hED hx)
  refine ⟨hF,c,imageCycle F hF c,rfl,?_,rfl⟩
  have h₁ : imageCycle G hGE c = imageCycle G hG u :=
    Subtype.ext (congrArg (((chainMap ℤ ℤ G).f (n+1)).hom) hu.symm)
  have h₂ : imageCycle G hG v = imageCycle f hf a := by
    apply Subtype.ext
    change ((chainMap ℤ ℤ G).f (n+1)).hom v.val = ((chainMap ℤ ℤ f).f (n+1)).hom a.val
    rw [hv,← he,P202.SingularChains.chainMap_comp]
    rfl
  have h₃ : imageCycle f hf a' = d' := Subtype.ext had
  rw [imagePrism hGE hF H hH,h₁,imageClass G hG u v huv,h₂,
    imageClass f hf a a' ha'.symm,h₃,hd']
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open P202Specs.SingularChains LocalSpec.Singular LocalCoefficients.Singular PDSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

theorem stackedDegree : SeamSpec.stackedDegree := by
  intro X W A E Y _ n T B i f F δ hδ hF hi a c d hd z hc
  have pos : 0 < δ.val := hδ
  let r : C(I,I) := ⟨fun t => ⟨min 1 (t.val / δ.val),
    le_min zero_le_one (div_nonneg t.property.1 pos.le),min_le_left _ _⟩,by fun_prop⟩
  have small (t : I) : r (δ * t) = t := by
    apply Subtype.ext
    change min 1 (δ.val * t.val / δ.val) = t.val
    rw [mul_div_cancel_left₀ _ pos.ne',min_eq_right t.property.2]
  have big (t : I) (ht : δ ≤ t) : r t = 1 :=
    Subtype.ext (min_eq_left ((one_le_div pos).mpr ht))
  have r₀ : r 0 = 0 := by simpa using small 0
  have r₁ : r 1 = 1 := big 1 δ.property.2
  let D : Set W := {w | (F w).2 = 0 ∨ δ ≤ (F w).2}
  have hD : E ⊆ D := by
    intro w hw
    rcases hF hw with h|h
    · exact Or.inl h
    · exact Or.inr (h.symm ▸ (show δ ≤ (1 : I) from δ.property.2))
  have hA : Set.MapsTo i A D := by
    intro x hx
    change (F (i x)).2 = 0 ∨ δ ≤ (F (i x)).2
    rw [hi]
    rcases hd.1 hx with h|h <;> simp [h]
  let G : W ⟶ T := TopCat.ofHom ⟨fun w => ((F w).1,r (F w).2),
    F.hom.continuous.fst.prodMk (r.continuous.comp F.hom.continuous.snd)⟩
  have hG : Set.MapsTo G D B := by
    rintro w (h|h)
    · exact Or.inl ((congrArg r h).trans r₀)
    · exact Or.inr (big _ h)
  have eq : i ≫ G = f := by
    ext x : 1
    change ((F (i x)).1,r (F (i x)).2) = f x
    rw [hi]
    exact Prod.ext rfl (small _)
  let H : TopCat.Homotopy G F := {
    toFun := fun p => ((F p.2).1,Set.Icc.convexComb (G p.2).2 (F p.2).2 p.1)
    continuous_toFun := (F.hom.continuous.comp continuous_snd).fst.prodMk
      (Set.Icc.continuous_convexComb_prod.comp
        ((G.hom.continuous.comp continuous_snd).snd.prodMk
          ((F.hom.continuous.comp continuous_snd).snd.prodMk continuous_fst)))
    map_zero_left := fun _ => Prod.ext rfl (Set.Icc.convexComb_zero _ _)
    map_one_left := fun _ => Prod.ext rfl (Set.Icc.convexComb_one _ _) }
  refine degreeByRestriction i f F G hA hD hG eq H ?_ a c d hd ?_
  · intro t w hw
    have he : (G w).2 = (F w).2 := by
      change r (F w).2 = _
      rcases hF hw with h|h
      · rw [h,r₀]
      · rw [h,r₁]
    change Set.Icc.convexComb (G w).2 (F w).2 t = 0 ∨
      Set.Icc.convexComb (G w).2 (F w).2 t = 1
    rw [he,Set.Icc.convexComb_eq]
    exact hF hw
  · let j : W ⟶ W := 𝟙 W
    have hj : Set.MapsTo j E D := fun _ h => hD h
    have ej (z : Chains ℤ W (n+1)) : ((chainMap ℤ ℤ j).f (n+1)).hom z = z := by
      unfold j
      rw [P202.SingularChains.chainMap_id]
      rfl
    refine ⟨imageCycle j hj c,imageCycle i hA a,ej _,rfl,?_⟩
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨0,?_⟩
    change diff W D (n+1) 0 = π W D (n+1)
      (((chainMap ℤ ℤ j).f (n+1)).hom c.val - ((chainMap ℤ ℤ i).f (n+1)).hom a.val)
    have hm : Set.MapsTo j {w | δ ≤ (F w).2} D := fun _ h => Or.inr h
    rw [map_zero,ej,← ej (c.val - _),← push_π j hm,hc,map_zero]
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open GEO12 TOP05.CollarSpec SmoothManifolds.CollarData Set SeamSpec
open TOP05.Collars
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

lemma paste {X Y W Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] [TopologicalSpace Z] [CompactSpace X] [CompactSpace Y] [T2Space W]
    (i : C(X,W)) (j : C(Y,W)) (hi : Function.Injective i) (hj : Function.Injective j)
    (cover : range i ∪ range j = univ) (f : C(X,Z)) (g : C(Y,Z))
    (matchOn : ∀ x y, i x = j y → f x = g y) :
    ∃ F : C(W,Z), (∀ x, F (i x) = f x) ∧ ∀ y, F (j y) = g y := by
  let q := Sum.elim i j
  let u := Sum.elim f g
  have sur : Function.Surjective q := by
    intro w
    have hw : w ∈ range i ∪ range j := cover.symm ▸ mem_univ w
    rcases hw with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr y,rfl⟩
  have factor : ∀ p r, q p = q r → u p = u r := by
    rintro (x|y) (z|w) e
    · exact congrArg f (hi e)
    · exact matchOn x w e
    · exact (matchOn z y e.symm).symm
    · exact congrArg g (hj e)
  choose k hk using (show ∀ w, ∃ x, q x = w from sur)
  have eq (x) : u (k (q x)) = u x := factor _ _ (hk _)
  have cq := Topology.IsQuotientMap.of_surjective_continuous sur (i.continuous.sumElim j.continuous)
  have cu : Continuous (u ∘ k) := by
    apply cq.continuous_iff.mpr
    rw [show (u ∘ k) ∘ q = u from funext eq]
    exact f.continuous.sumElim g.continuous
  exact ⟨⟨_,cu⟩,fun x => eq (.inl x),fun y => eq (.inr y)⟩

variable {A B M : Manifold}

open SeamNormalGlue (half upper zone)

def slice (b : Face M B) (d : Collar B) (u : I → CollarTime) (hu : Continuous u) :
    C(I × M,B) :=
  ⟨fun p => marked b d (p.2,u p.1),
    (marked_open b d).continuous.comp (continuous_snd.prodMk (hu.comp continuous_fst))⟩

lemma slice_inj (b : Face M B) (d : Collar B) (u : I → CollarTime) (hu : Continuous u)
    (hi : Function.Injective u) : Function.Injective (slice b d u hu) := by
  intro p q h
  have e : (p.2,u p.1) = (q.2,u q.1) := (marked_open b d).injective h
  exact Prod.ext (hi (congrArg Prod.snd e)) (congrArg Prod.fst e)

lemma inZone (b : Face M B) (d : Collar B) (x : M) (t : CollarTime) :
    marked b d (x,t) ∈ zone b d ↔ t.val < 1/2 := by
  constructor
  · rintro ⟨z,hz,e⟩
    have he := (marked_open b d).injective e
    subst z
    exact hz
  · exact fun h => ⟨(x,t),h,rfl⟩

lemma outside (b : Face M B) (d : Collar B) (x : B) (h : x ∈ outer b) :
    x ∉ zone b d := by
  rintro ⟨⟨y,t⟩,_,e⟩
  have eq : (b.incl y,t) = ((⟨x,h.1⟩ : Boundary B),timeZero) :=
    d.toHomeomorph.injective (Subtype.ext (e.trans (d.zero_section ⟨x,h.1⟩).symm))
  exact h.2 ⟨y,congrArg (fun p => p.1.val) eq⟩

lemma buildStack [CompactSpace A] [CompactSpace B] (hm : Closed M)
    (a : Face M A) (b : Face M B) (c : Collar A) (d : Collar B) :
    ∃ s : Stack a b c d, ∀ t x, s.shift (atTime d (b.incl x) (half t)) =
      atTime d (b.incl x) (upper t) := by
  have : CompactSpace M := hm.1
  obtain ⟨W,hW,i,j,dim,hi,hj,cover,seam,bd,patch,neg,pos,smooth,opened,reg⟩ :=
    TOP05.Collars.glue A B M hm a b c d
  have ch : Continuous half := by unfold half; fun_prop
  have cu : Continuous upper := by unfold upper; fun_prop
  have cb : Continuous bandTime := by unfold bandTime; fun_prop
  let L := slice b d half ch
  let U := slice b d upper cu
  let R := slice b d bandTime cb
  have iL : Function.Injective L := slice_inj b d _ _ (by
    intro x y e
    apply Subtype.ext
    have he : x.val / 2 = y.val / 2 := congrArg Subtype.val e
    linarith)
  have iU : Function.Injective U := slice_inj b d _ _ (by
    intro x y e
    apply Subtype.ext
    have he : (1+x.val)/4 = (1+y.val)/4 := congrArg Subtype.val e
    linarith)
  have iR : Function.Injective R := slice_inj b d _ _ (by
    intro x y e
    apply Subtype.ext
    have he : x.val / 4 = y.val / 4 := congrArg Subtype.val e
    linarith)
  let K := (zone b d)ᶜ
  have hK : IsClosed K := ((marked_open b d).isOpenMap _
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)).isClosed_compl
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let J : C(K,B) := ⟨Subtype.val,continuous_subtype_val⟩
  have cov : range L ∪ range J = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ zone b d
    · obtain ⟨⟨x,t⟩,ht,rfl⟩ := hy
      change t.val < 1/2 at ht
      let s : I := ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
      have eq : half s = t := Subtype.ext (show 2*t.val/2 = t.val by ring)
      exact Or.inl ⟨(s,x),congrArg (fun u => marked b d (x,u)) eq⟩
    · exact Or.inr ⟨⟨y,hy⟩,rfl⟩
  have same (p : I × M) (hp : L p ∈ K ∨ U p ∈ K) : U p = L p := by
    have h : upper p.1 = half p.1 := by
      apply Subtype.ext
      change (1+p.1.val)/4 = p.1.val/2
      rcases hp with h|h
      · have hn := mt (inZone b d p.2 (half p.1)).mpr h
        change ¬p.1.val / 2 < 1/2 at hn
        linarith [p.1.property.2]
      · have hn := mt (inZone b d p.2 (upper p.1)).mpr h
        change ¬(1+p.1.val)/4 < 1/2 at hn
        linarith [p.1.property.2]
    exact congrArg (fun u => marked b d (p.2,u)) h
  obtain ⟨k,hk,fix⟩ := paste L J iL Subtype.val_injective cov U J (by
    intro p y e
    exact (same p (.inl (e.symm ▸ y.property : L p ∈ K))).trans e)
  have outsideK (x : B) (hx : x ∈ K) : k x = x := fix ⟨x,hx⟩
  have splitK (x : B) : x ∈ range L ∨ x ∈ K := by
    have hx : x ∈ range L ∪ range J := by rw [cov]; trivial
    rcases hx with h|⟨z,rfl⟩
    · exact Or.inl h
    · exact Or.inr z.property
  have cross (p : I × M) (y : B) (hy : y ∈ K) (e : k (L p) = k y) : L p = y := by
    rw [hk,outsideK y hy] at e
    exact (same p (.inr (e.symm ▸ hy))).symm.trans e
  have ik : Function.Injective k := by
    intro x y e
    rcases splitK x with ⟨p,rfl⟩|hx <;> rcases splitK y with ⟨q,rfl⟩|hy
    · rw [hk,hk] at e
      exact congrArg L (iU e)
    · exact cross p _ hy e
    · exact (cross q _ hx e.symm).symm
    · rwa [outsideK x hx,outsideK y hy] at e
  have start (x : M) : R (0,x) = edge b x := by
    have h : bandTime 0 = timeZero := Subtype.ext (show (0:ℝ)/4 = 0 by ring)
    exact (congrArg (fun t => marked b d (x,t)) h).trans (d.zero_section (b.incl x))
  have finish (x : M) : R (1,x) = k (edge b x) := by
    have e : L (0,x) = edge b x := by
      have h : half 0 = timeZero := Subtype.ext (show (0:ℝ)/2 = 0 by ring)
      exact (congrArg (fun t => marked b d (x,t)) h).trans (d.zero_section (b.incl x))
    rw [← e,hk]
    have eq : bandTime 1 = upper 0 := Subtype.ext (show (1:ℝ)/4 = (1+0)/4 by ring)
    exact congrArg (fun t => marked b d (x,t)) eq
  refine ⟨⟨W,hW,dim,⟨i,hi.2.continuous⟩,⟨j,hj.2.continuous⟩,hi,hj,cover,seam,bd,
    patch,neg,pos,smooth,opened,reg,k,(k.continuous.isClosedEmbedding ik).isEmbedding,
    outsideK,fun x hx => outsideK x (outside b d x hx),R,fun _ _ => rfl,start,finish,
    (R.continuous.isClosedEmbedding iR).isEmbedding,?_,?_⟩,fun t x => hk (t,x)⟩
  · apply eq_univ_of_forall
    intro y
    rcases splitK y with ⟨⟨t,x⟩,rfl⟩ | hy
    · by_cases ht : t.val ≤ 1/2
      · let s : I := ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
        have eq : bandTime s = half t := Subtype.ext (show 2*t.val/4 = t.val/2 by ring)
        exact Or.inl ⟨(s,x),congrArg (fun u => marked b d (x,u)) eq⟩
      · let s : I := ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩
        have eq : upper s = half t :=
          Subtype.ext (show (1+(2*t.val-1))/4 = t.val/2 by ring)
        exact Or.inr ⟨L (s,x),(hk _).trans (congrArg (fun u => marked b d (x,u)) eq)⟩
    · exact Or.inr ⟨y,outsideK y hy⟩
  · rintro ⟨t,x⟩ y
    constructor
    · intro e
      have ht : t = 1 := by
        rcases splitK y with ⟨⟨s,z⟩,rfl⟩ | hy
        · rw [hk] at e
          have hz : (x,bandTime t) = (z,upper s) := (marked_open b d).injective e
          have he : t.val/4 = (1+s.val)/4 := congrArg (fun p => p.2.val) hz
          exact Subtype.ext (show t.val = 1 by linarith [s.property.1,t.property.2])
        · rw [outsideK y hy] at e
          exact (hy (e ▸ (inZone b d x (bandTime t)).mpr
            (show t.val/4 < 1/2 by linarith [t.property.2]))).elim
      subst t
      exact ⟨rfl,ik ((finish x).symm.trans e)⟩
    · rintro ⟨ht,hy⟩
      change t = 1 at ht
      subst t y
      exact finish x

lemma pasteStack [CompactSpace A] [CompactSpace B] [CompactSpace M]
    {a : Face M A} {b : Face M B} {c : Collar A} {d : Collar B}
    (s : Stack a b c d) {Z : Type} [TopologicalSpace Z]
    (f : C(A,Z)) (g : C(B,Z)) (h : C(I × M,Z))
    (hf : ∀ x, f (edge a x) = h (0,x)) (hg : ∀ x, g (edge b x) = h (1,x)) :
    ∃ F : C(s.W,Z), (∀ x, F (s.i x) = f x) ∧
      (∀ x, F (s.j (s.shift x)) = g x) ∧ ∀ p, F (s.j (s.strip p)) = h p := by
  obtain ⟨u,hu,hv⟩ := paste s.strip s.shift s.inserted.injective s.shifted.injective
    s.partition h g (by
      rintro ⟨t,x⟩ y e
      obtain ⟨ht,hy⟩ := (s.joint _ _).mp e
      change t = 1 at ht
      subst t y
      exact (hg x).symm)
  obtain ⟨F,hF,hG⟩ := paste s.i s.j s.left.2.injective s.right.2.injective s.cover f u (by
    intro x y e
    obtain ⟨z,rfl,rfl⟩ := (s.seam x y).mp e
    rw [hf,← s.initial,hu])
  exact ⟨F,hF,fun x => (hG _).trans (hv x),fun p => (hG _).trans (hu p)⟩

lemma glueMapsOn :
  ∀ (A B M : Manifold) [CompactSpace A] [CompactSpace B], Closed M →
  ∀ (a : Face M A) (b : Face M B) (c : Collar A) (d : Collar B)
    (s : Stack a b c d) {Y : Type} [TopologicalSpace Y] (f : C(A,Y × I)) (g : C(B,Y × I))
    (h : C(I × M,Y)),
    (∀ x, f (edge a x) = (h (0,x),1)) →
    (∀ x, g (edge b x) = (h (1,x),0)) →
    (∀ x ∈ outer a, (f x).2 = 0) → (∀ x ∈ outer b, (g x).2 = 1) →
    ∃ (F : C(s.W,Y × I)),
      (∀ x, F (s.i x) = ((f x).1,portion (f x).2)) ∧
      (∀ x, F (s.j (s.shift x)) = ((g x).1,last (g x).2)) ∧
      (∀ t x, F (s.j (s.strip (t,x))) = (h (t,x),middle t)) ∧
      MapsTo F (Boundary s.W) {p | p.2 = 0 ∨ p.2 = 1} := by
  intro A B M _ _ hm a b c d s Y _ f g h hf hg lf rg
  have : CompactSpace M := hm.1
  let L : C(A,Y × I) := ⟨fun x => ((f x).1,portion (f x).2),by unfold portion; fun_prop⟩
  let R : C(B,Y × I) := ⟨fun x => ((g x).1,last (g x).2),by unfold last; fun_prop⟩
  let P : C(I × M,Y × I) := ⟨fun x => (h x,middle x.1),by unfold middle; fun_prop⟩
  obtain ⟨F,hL,hR,hP⟩ := pasteStack s L R P (by
    intro x
    change ((f (edge a x)).1,portion (f (edge a x)).2) = (h (0,x),middle 0)
    rw [hf]
    exact Prod.ext rfl (Subtype.ext (show (1:ℝ)/3 = (1+0)/3 by ring))) (by
    intro x
    change ((g (edge b x)).1,last (g (edge b x)).2) = (h (1,x),middle 1)
    rw [hg]
    exact Prod.ext rfl (Subtype.ext (show ((2:ℝ)+0)/3 = (1+1)/3 by ring)))
  refine ⟨F,hL,hR,fun t x => hP (t,x),?_⟩
  rw [s.bd]
  rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
  · rw [hL]
    left
    change portion (f x).2 = 0
    rw [lf x hx]
    exact Subtype.ext (show (0:ℝ)/3 = 0 by ring)
  · have e := hR x
    rw [s.fixedOuter x hx] at e
    rw [e]
    right
    change last (g x).2 = 1
    rw [rg x hx]
    exact Subtype.ext (show ((2:ℝ)+1)/3 = 1 by ring)

theorem glueMaps : SeamSpec.glueMaps := by
  intro A B M _ _ hm a b c d Y _ f g h hf hg lf rg
  obtain ⟨s,_⟩ := buildStack hm a b c d
  exact ⟨s,glueMapsOn A B M hm a b c d s f g h hf hg lf rg⟩
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open GEO12 TOP05.CollarSpec P202Specs.SingularChains LocalSpec.Singular
open LocalCoefficients.Singular PDSpec SeamSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

lemma send_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (c : Chains ℤ X n) : send (f ≫ g) n c = send g n (send f n c) := by
  unfold send
  rw [P202.SingularChains.chainMap_comp]
  rfl

lemma send_boundary {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (c : Chains ℤ X (n+1)) : bdChain Y n (send f (n+1) c) =
    send f n (bdChain X n c) :=
  congrArg (fun g => g c) ((chainMap ℤ ℤ f).comm (n+1) n)

lemma send_zero {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) {D : Set Y}
    (h : ∀ x, f x ∈ D) (c : Chains ℤ X n) : π Y D n (send f n c) = 0 := by
  let g : X ⟶ TopCat.of D := TopCat.ofHom ⟨fun x => ⟨f x,h x⟩,f.hom.continuous.subtype_mk _⟩
  have e : f = g ≫ inclusion D := rfl
  rw [e,send_comp]
  exact π_inclusion (Set.Subset.rfl : D ⊆ D) _

lemma send_supported {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ} {D : Set Y} {E : Set X}
    (h : Set.MapsTo f E D) (c : Chains ℤ X n) (hc : π X E n c = 0) :
    π Y D n (send f n c) = 0 :=
  (push_π f h c).symm.trans ((congrArg (push f h n) hc).trans (map_zero _))

theorem assemble : SeamSpec.assemble := by
  intro A B M a b c d s Y _ n T ends f g h F hL hR hP hF u v z deg p q w hu hv hw i j
  have seam : edgeMap a ≫ i = edgeMap b ≫ j := by
    ext x : 1
    exact (s.seam _ _).mpr ⟨x,rfl,rfl⟩
  have li : Set.MapsTo i (outer a) (Boundary s.W) := by
    rw [s.bd]
    exact fun x hx => Or.inl ⟨x,hx,rfl⟩
  have rj : Set.MapsTo j (outer b) (Boundary s.W) := by
    rw [s.bd]
    exact fun x hx => Or.inr ⟨x,hx,rfl⟩
  let r := send i (n+1) u.val + send j (n+1) v.val - send (edgeMap b ≫ j) (n+1) w
  have hr : r ∈ cycles (X := top s.W) (Boundary s.W) (n+1) := by
    change π (top s.W) (Boundary s.W) n (bdChain (top s.W) n r) = 0
    have e : bdChain (top s.W) n r =
        send i n (bdChain (top A) n u.val - send (edgeMap a) n p) +
        send j n (bdChain (top B) n v.val - send (edgeMap b) n q) := by
      dsimp only [r]
      rw [map_sub,map_add,send_boundary,send_boundary,send_boundary,hw,
        map_add,map_sub,map_sub,← send_comp,← send_comp,seam]
      abel
    rw [e,map_add,send_supported i li _ hu,send_supported j rj _ hv,zero_add]
  have rest : r - send i (n+1) u.val =
      send j (n+1) (v.val - send (edgeMap b) (n+1) w) := by
    dsimp only [r]
    rw [send_comp,map_sub]
    abel
  refine ⟨⟨r,hr⟩,rfl,?_,?_,?_⟩
  · change π _ _ _ (r - _) = 0
    rw [rest]
    exact send_zero (D := Set.range s.j) j _ (fun x => ⟨x,rfl⟩) _
  · change π _ _ _ (r - _) = 0
    have rest' : r - send j (n+1) v.val =
        send i (n+1) (u.val - send (edgeMap a) (n+1) w) := by
      dsimp only [r]
      rw [← seam,send_comp,map_sub]
      abel
    rw [rest']
    exact send_zero (D := Set.range s.i) i _ (fun x => ⟨x,rfl⟩) _
  · let δ := portion 1
    have pos : 0 < δ := show (0:ℝ) < 1/3 by norm_num
    have first (x : A) : F (s.i x) = ((f x).1,δ * (f x).2) := by
      rw [hL]
      exact Prod.ext rfl (Subtype.ext (show (f x).2.val/3 = 1/3 * (f x).2.val by ring))
    have later (y : B) : δ ≤ (F (s.j y)).2 := by
      have hcov : y ∈ Set.range s.strip ∪ Set.range s.shift := by rw [s.partition]; trivial
      rcases hcov with ⟨⟨t,x⟩,rfl⟩|⟨x,rfl⟩
      · rw [hP]
        change (1:ℝ)/3 ≤ (1+t.val)/3
        linarith [t.property.1]
      · rw [hR]
        change (1:ℝ)/3 ≤ (2+(g x).2.val)/3
        linarith [(g x).2.property.1]
    refine stackedDegree (Y := Y) i (TopCat.ofHom f) (TopCat.ofHom F) δ pos
      hF first u ⟨r,hr⟩ z deg ?_
    change π (top s.W) {w | δ ≤ (F w).2} (n+1) (r - send i (n+1) u.val) = 0
    rw [rest]
    exact send_zero j _ later _
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open P202Specs.SingularChains LocalSpec.Singular LocalCoefficients.Singular SeamSpec
open P202Specs.RelativeSingularChains Opposite Set
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {X Y Z : TopCat.{0}} {n : ℕ}

abbrev simplexMap (e : X ⟶ Y) (n : ℕ) := (TopCat.toSSet.map e).app (op ⦋n⦌)

lemma simplexInj {e : X ⟶ Y} (he : Function.Injective e) (n : ℕ) :
    Function.Injective (simplexMap e n) := by
  intro s t h
  apply (simplexEquiv X n).injective
  ext x
  exact he (congrArg (fun z => simplexEquiv Y n z x) h)

lemma supported_iff {D : Set X} (c : Chains ℤ X n) :
    π X D n c = 0 ↔ ∀ s : Simplex X n, (¬ ∀ x, simplexEquiv X n s x ∈ D) → c s = 0 := by
  rw [← LinearMap.mem_ker,π_ker]
  let P : Pair := ⟨X,D⟩
  change c ∈ range (Finsupp.mapDomain (simplexMap P.inclusion n)) ↔ _
  rw [Finsupp.mem_range_mapDomain_iff _ (P202.RelativeSingularChains.simplex_injective P n)]
  exact forall_congr' fun s => by
    rw [show s ∈ range (simplexMap P.inclusion n) ↔ ∀ x, simplexEquiv X n s x ∈ D from
      P202.RelativeSingularChains.simplex_image P n s]

lemma detect {e : X ⟶ Y} (he : Function.Injective e) {D : Set Y}
    (sep : ∀ x, e x ∉ D) (c : Chains ℤ X n) (hc : π Y D n (send e n c) = 0) :
    c = 0 := by
  apply Finsupp.ext
  intro s
  have h := (supported_iff _).mp hc (simplexMap e n s)
    (fun h => sep _ (h (.single 0)))
  exact (Finsupp.mapDomain_apply_of_injective (simplexInj he n) c s).symm.trans h

lemma splitAlong (e : X ⟶ Y) (he : Topology.IsEmbedding e)
    {S D : Set Y} (_sep : ∀ x, e x ∉ D)
    (split : ∀ s : Simplex Y n, (∀ x, simplexEquiv Y n s x ∈ S) →
      (∀ x, simplexEquiv Y n s x ∈ D) ∨ ∀ x, simplexEquiv Y n s x ∈ range e)
    (c : Chains ℤ Y n) (hc : π Y S n c = 0) :
    ∃ p : Chains ℤ X n, π Y D n (c - send e n p) = 0 := by
  let j := simplexMap e n
  have hj : Function.Injective j := simplexInj he.injective n
  let p := Finsupp.comapDomain j c hj.injOn
  refine ⟨p,(supported_iff _).mpr ?_⟩
  intro s hs
  rw [Finsupp.sub_apply,sub_eq_zero]
  by_cases h : s ∈ range j
  · obtain ⟨a,rfl⟩ := h
    change c (j a) = Finsupp.mapDomain j p (j a)
    rw [Finsupp.mapDomain_apply_of_injective hj]
    rfl
  · change c s = Finsupp.mapDomain j p s
    rw [Finsupp.mapDomain_of_notMem_range p s h]
    apply (supported_iff _).mp hc
    intro hS
    have lift := (split s hS).resolve_left hs
    choose f hf using lift
    have cf : Continuous f := he.isInducing.continuous_iff.mpr
      (show Continuous (e ∘ f) by rw [show e ∘ f = simplexEquiv Y n s from funext hf]
                                  exact (simplexEquiv Y n s).continuous)
    apply h
    refine ⟨(simplexEquiv X n).symm ⟨f,cf⟩,?_⟩
    apply (simplexEquiv Y n).injective
    unfold j simplexMap
    rw [P202.SingularChains.simplexEquiv_postcomp,Equiv.apply_symm_apply]
    exact ContinuousMap.ext hf

lemma splitHeight (e : X ⟶ Y) (he : Topology.IsEmbedding e)
    {S D : Set Y} (cover : ∀ y ∈ S, y ∈ D ∨ y ∈ range e)
    (height : C(Y,I)) (lo : ∀ y ∈ D, height y = 0) (hi : ∀ x, height (e x) = 1)
    (c : Chains ℤ Y n) (hc : π Y S n c = 0) :
    ∃ p : Chains ℤ X n, π Y D n (c - send e n p) = 0 := by
  apply splitAlong e he (S := S) (fun x hx => zero_ne_one ((lo _ hx).symm.trans (hi x))) _ c hc
  intro s hs
  let t := height.comp (simplexEquiv Y n s)
  have h : ∀ x, t x = 0 ∨ t x = 1 := by
    intro x
    rcases cover _ (hs x) with h|⟨y,hy⟩
    · exact Or.inl (lo _ h)
    · exact Or.inr ((congrArg height hy.symm).trans (hi _))
  have ct : ∀ x y, t x = t y := by
    let D' : Set I := {0,1}
    have hd : Set.Finite D' := by simp [D']
    have : DiscreteTopology D' := isDiscrete_iff_discreteTopology.mp hd.isDiscrete
    let u := fun x => (⟨t x,h x⟩ : D')
    have cu : Continuous u := t.continuous.subtype_mk _
    exact fun x y => congrArg Subtype.val (PreconnectedSpace.constant inferInstance cu (x := x) (y := y))
  rcases h (.single 0) with h₀|h₁
  · left
    intro x
    apply (cover _ (hs x)).resolve_right
    rintro ⟨y,hy⟩
    exact zero_ne_one (h₀.symm.trans ((ct _ x).trans
      ((congrArg height hy.symm).trans (hi _))))
  · right
    intro x
    exact (cover _ (hs x)).resolve_left fun hx =>
      zero_ne_one ((lo _ hx).symm.trans ((ct x _).trans h₁))

lemma bd_sq (c : Chains ℤ X (n+2)) : bdChain X n (bdChain X (n+1) c) = 0 :=
  DFunLike.congr_fun (P202.SingularChains.boundary_squared ℤ ℤ X n) c

lemma bd_supported {D : Set X} (c : Chains ℤ X (n+1)) (hc : π X D (n+1) c = 0) :
    π X D n (bdChain X n c) = 0 :=
  (diff_π c).symm.trans ((congrArg (diff X D n) hc).trans (map_zero _))

lemma seam_cycle {D : Set Y} {e : X ⟶ Y} (he : Function.Injective e)
    (sep : ∀ x, e x ∉ D) (c : Chains ℤ Y (n+2)) (p : Chains ℤ X (n+1))
    (hp : π Y D (n+1) (bdChain Y (n+1) c - send e (n+1) p) = 0) :
    bdChain X n p = 0 := by
  have h := bd_supported _ hp
  rw [map_sub,bd_sq,zero_sub,send_boundary,map_neg,neg_eq_zero] at h
  exact detect he sep _ h

lemma prism {f g : X ⟶ Y} (H : TopCat.Homotopy f g)
    (p : Chains ℤ X (n+1)) (hp : bdChain X n p = 0) :
    ∃ w : Chains ℤ Y (n+2), bdChain Y (n+1) w = send g (n+1) p - send f (n+1) p := by
  let K := P202.PrismHomotopy.chainPrism ℤ ℤ H
  have k := K.comm (n+1)
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)] at k
  have eq := congrArg (fun u => u p) k
  let L : Chains ℤ X n →ₗ[ℤ] Chains ℤ Y (n+1) := (K.hom n (n+1)).hom
  change send g (n+1) p = L (bdChain X n p) +
    bdChain Y (n+1) ((K.hom (n+1) (n+2)).hom p) + send f (n+1) p at eq
  rw [hp,map_zero,zero_add] at eq
  exact ⟨_,eq_sub_of_add_eq eq.symm⟩

lemma reflectBoundary {f g : X ⟶ Y} (H : TopCat.Homotopy f g)
    (r : Y ⟶ X) (K : TopCat.Homotopy (f ≫ r) (𝟙 X))
    (p q : Chains ℤ X (n+1)) (hp : bdChain X n p = 0) (hq : bdChain X n q = 0)
    (w : Chains ℤ Y (n+2)) (hw : bdChain Y (n+1) w = send f (n+1) p + send g (n+1) q) :
    ∃ z : Chains ℤ X (n+2), bdChain X (n+1) z = p + q := by
  obtain ⟨v,hv⟩ := prism H q hq
  obtain ⟨u,hu⟩ := prism K (p+q) (by rw [map_add,hp,hq,add_zero])
  have id : send (𝟙 X) (n+1) (p+q) = p+q := by
    unfold send
    rw [P202.SingularChains.chainMap_id]
    rfl
  rw [id,send_comp,map_add] at hu
  refine ⟨u + send r (n+2) (w-v),?_⟩
  rw [map_add,hu,send_boundary,map_sub,hw,hv,show
    send f (n+1) p + send g (n+1) q - (send g (n+1) q - send f (n+1) q) =
    send f (n+1) p + send f (n+1) q by abel,sub_add_cancel]

lemma endCorrection {D : Set Y} {A : Set X} {B : Set Z}
    (f : X ⟶ Y) (g : Z ⟶ Y)
    (u : PDSpec.cycles A (n+1)) (v : PDSpec.cycles B (n+1)) (z : PDSpec.H D (n+1))
    (hf : PDSpec.pairDegreeOne (A := A) (B := D) f (PDSpec.cls u) z)
    (hg : PDSpec.pairDegreeOne (A := B) (B := D) g (PDSpec.cls v) z) :
    ∃ w : Chains ℤ Y (n+1), π Y D (n+1) w = 0 ∧
      bdChain Y n w = send f n (bdChain X n u.val) - send g n (bdChain Z n v.val) := by
  have eq : PDSpec.cls (imageCycle f hf.1 u) = PDSpec.cls (imageCycle g hg.1 v) := by
    obtain ⟨u',a,hu,ha,he⟩ := hf.2
    obtain ⟨v',b,hv,hb,he'⟩ := hg.2
    rw [imageClass f hf.1 u u' hu.symm,imageClass g hg.1 v v' hv.symm,
      show imageCycle f hf.1 u' = a from Subtype.ext he,
      show imageCycle g hg.1 v' = b from Subtype.ext he',ha,hb]
  have h : π Y D (n+1) (send f (n+1) u.val - send g (n+1) v.val) ∈
      LinearMap.range (diff Y D (n+1)) := (Submodule.Quotient.eq _).mp eq
  obtain ⟨l,hl⟩ := h
  obtain ⟨k,rfl⟩ := π_surj Y D (n+2) l
  rw [diff_π] at hl
  refine ⟨send f (n+1) u.val - send g (n+1) v.val - bdChain Y (n+1) k,?_,?_⟩
  · exact (map_sub _ _ _).trans (sub_eq_zero.mpr hl.symm)
  · rw [map_sub,bd_sq,sub_zero,map_sub,send_boundary,send_boundary]

abbrev tube (Y : TopCat.{0}) := TopCat.of (Y × I)
def baseEnd (Y : TopCat.{0}) : Set (tube Y) := {p | p.2 = 0}
def bothEnds (Y : TopCat.{0}) : Set (tube Y) := {p | p.2 = 0 ∨ p.2 = 1}
def capEnd (Y : TopCat.{0}) : Y ⟶ tube Y :=
  TopCat.ofHom ⟨fun y => (y,1),continuous_id.prodMk continuous_const⟩
def foot (Y : TopCat.{0}) : tube Y ⟶ Y := TopCat.ofHom ⟨Prod.fst,continuous_fst⟩

lemma cancelEnds {M : TopCat.{0}} {L : Set X} {R : Set Z}
    (a : M ⟶ X) (b : M ⟶ Z) (e k : M ⟶ Y) (f : X ⟶ tube Y) (g : Z ⟶ tube Y)
    (hf : ∀ x, f (a x) = (e x,1)) (hg : ∀ x, g (b x) = (k x,0))
    (lo : ∀ x ∈ L, (f x).2 = 0) (hi : ∀ x ∈ R, (g x).2 = 1)
    (u : Chains ℤ X (n+1)) (v : Chains ℤ Z (n+1))
    (p q : Chains ℤ M n)
    (hp : π X L n (bdChain X n u - send a n p) = 0)
    (hq : π Z R n (bdChain Z n v - send b n q) = 0)
    (w : Chains ℤ (tube Y) (n+1)) (hw : π (tube Y) (bothEnds Y) (n+1) w = 0)
    (dw : bdChain (tube Y) n w = send f n (bdChain X n u) - send g n (bdChain Z n v)) :
    ∃ t : Chains ℤ Y (n+1), bdChain Y n t = send e n p + send k n q := by
  have he : Topology.IsEmbedding (capEnd Y) := isEmbedding_prodMkLeft (1 : I)
  obtain ⟨c,hc⟩ := splitHeight (capEnd Y) he (D := baseEnd Y) (by
    rintro y (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨y.1,Prod.ext rfl h.symm⟩)
    ⟨Prod.snd,continuous_snd⟩ (fun _ h => h) (fun _ => rfl) w hw
  have ht := bd_supported _ hc
  rw [map_sub,dw,send_boundary] at ht
  have left := send_supported f (D := baseEnd Y) (fun x hx => lo x hx) _ hp
  have af : a ≫ f = e ≫ capEnd Y := by ext x : 1; exact hf x
  rw [map_sub,← send_comp,af,send_comp,map_sub,sub_eq_zero] at left
  let G := g ≫ foot Y
  have ge : b ≫ G = k := by
    ext x : 1
    exact congrArg Prod.fst (hg x)
  have zero : π (tube Y) (baseEnd Y) n (send g n (send b n q)) = 0 := by
    rw [← send_comp]
    exact send_zero _ _ (D := baseEnd Y) (fun x => congrArg Prod.snd (hg x)) _
  have right : send g n (bdChain Z n v - send b n q) =
      send (G ≫ capEnd Y) n (bdChain Z n v - send b n q) := by
    have hr : bdChain Z n v - send b n q ∈ (π Z R n).ker := hq
    rw [π_ker] at hr
    obtain ⟨r,hr⟩ := hr
    let j := Pair.inclusion (⟨Z,R⟩ : Pair)
    have eq : j ≫ g = j ≫ G ≫ capEnd Y := by
      ext x : 1
      exact Prod.ext rfl (hi x.val x.property)
    change send j n r = _ at hr
    rw [← hr,← send_comp,← send_comp,eq]
  rw [map_sub,send_comp,map_sub,← send_comp b G,ge] at right
  have rb := congrArg (π (tube Y) (baseEnd Y) n) right
  rw [map_sub,zero,sub_zero] at rb
  refine ⟨c + send G (n+1) v,sub_eq_zero.mp ?_⟩
  apply detect he.injective (D := baseEnd Y) (fun _ h => one_ne_zero h)
  rw [map_sub,map_sub,left,rb] at ht
  simp only [map_sub] at ht
  simp only [map_add,send_boundary,map_sub]
  have hneg := congrArg Neg.neg ht
  rw [neg_zero] at hneg
  rw [← hneg]
  abel
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open GEO12 TOP05.CollarSpec P202Specs.SingularChains LocalSpec.Singular
open LocalCoefficients.Singular PDSpec SeamSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

lemma extractSeam {A M : Manifold} (a : Face M A) (height : C(A,I))
    (lo : ∀ x ∈ outer a, height x = 0) (hi : ∀ x, height (edge a x) = 1)
    {n : ℕ} (u : cycles (X := top A) (Boundary A) (n+2)) :
    ∃ p : Chains ℤ (top M) (n+1),
      π (top A) (outer a) (n+1) (bdChain (top A) (n+1) u.val - send (edgeMap a) (n+1) p) = 0 ∧
      bdChain (top M) n p = 0 := by
  have emb : Topology.IsEmbedding (edgeMap a) := a.embed.2
  obtain ⟨p,hp⟩ := splitHeight (edgeMap a) emb (S := Boundary A) (D := outer a)
    (fun y hy => or_iff_not_imp_right.mpr fun h => ⟨hy,h⟩) height lo hi
    (bdChain (top A) (n+1) u.val) u.property
  exact ⟨p,hp,seam_cycle emb.injective (fun x hx => hx.2 ⟨x,rfl⟩) u.val p hp⟩

lemma stackCyclesOn :
  ∀ (A B M : Manifold) [CompactSpace A] [CompactSpace B], Closed M →
  ∀ (a : Face M A) (b : Face M B) (c : Collar A) (d : Collar B)
    (s : Stack a b c d) {Y : Type} [TopologicalSpace Y] (f : C(A,Y × I)) (g : C(B,Y × I))
    (e : M ≃ₕ Y) (h : C(I × M,Y)),
    (∀ x, h (0,x) = e x) →
    (∀ x, f (edge a x) = (h (0,x),1)) →
    (∀ x, g (edge b x) = (h (1,x),0)) →
    (∀ x ∈ outer a, (f x).2 = 0) → (∀ x ∈ outer b, (g x).2 = 1) →
    ∀ {n : ℕ},
    let T := TopCat.of (Y × I)
    let ends : Set T := {p | p.2 = 0 ∨ p.2 = 1}
    ∀ (u : cycles (X := top A) (Boundary A) (n+2))
      (v : cycles (X := top B) (Boundary B) (n+2)) (z : H ends (n+2)),
    pairDegreeOne (X := top A) (Y := T) (A := Boundary A) (B := ends)
      (TopCat.ofHom f) (cls u) z →
    pairDegreeOne (X := top B) (Y := T) (A := Boundary B) (B := ends)
      (TopCat.ofHom g) (cls v) z →
    ∃ (F : C(s.W,Y × I))
      (r : cycles (X := top s.W) (Boundary s.W) (n+2)) (w : Chains ℤ (top M) (n+2)),
      let i : top A ⟶ top s.W := TopCat.ofHom s.i
      let j : top B ⟶ top s.W := TopCat.ofHom s.j
      (∀ x, F (s.i x) = ((f x).1,portion (f x).2)) ∧
      (∀ x, F (s.j (s.shift x)) = ((g x).1,last (g x).2)) ∧
      (∀ t x, F (s.j (s.strip (t,x))) = (h (t,x),middle t)) ∧
      r.val = send i (n+2) u.val + send j (n+2) v.val - send (edgeMap b ≫ j) (n+2) w ∧
      π (top s.W) (Set.range s.j) (n+2) (r.val - send i (n+2) u.val) = 0 ∧
      π (top s.W) (Set.range s.i) (n+2) (r.val - send j (n+2) v.val) = 0 ∧
      pairDegreeOne (X := top s.W) (Y := T) (A := Boundary s.W) (B := ends)
        (TopCat.ofHom F) (cls r) z := by
  intro A B M _ _ hm a b c d s Y _ f g e h h₀ hf hg lo hi n T ends u v z du dv
  obtain ⟨F,hL,hR,hP,hF⟩ := glueMapsOn A B M hm a b c d s f g h hf hg lo hi
  obtain ⟨p,hp,dp⟩ := extractSeam a ⟨fun x => (f x).2,f.continuous.snd⟩
    lo (fun x => congrArg Prod.snd (hf x)) u
  obtain ⟨q,hq,dq⟩ := extractSeam b
    ⟨fun x => unitInterval.symm (g x).2,unitInterval.continuous_symm.comp g.continuous.snd⟩
    (fun x hx => (congrArg unitInterval.symm (hi x hx)).trans unitInterval.symm_one)
    (fun x => (congrArg (fun y => unitInterval.symm y.2) (hg x)).trans unitInterval.symm_zero) v
  let E : top M ⟶ TopCat.of Y := TopCat.ofHom e.toFun
  let G : top M ⟶ TopCat.of Y := TopCat.ofHom
    ⟨fun x => h (1,x),h.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let H : TopCat.Homotopy E G :=
    ⟨h,h₀,fun _ => rfl⟩
  let R : TopCat.of Y ⟶ top M := TopCat.ofHom e.invFun
  obtain ⟨K⟩ := e.left_inv
  let V : TopCat.Homotopy (E ≫ R) (𝟙 (top M)) :=
    ⟨K.toContinuousMap,K.apply_zero,K.apply_one⟩
  obtain ⟨w,hw,dw⟩ := endCorrection (X := top A) (Z := top B) (Y := T) (D := ends) (A := Boundary A) (B := Boundary B) (n := n+1) (TopCat.ofHom f) (TopCat.ofHom g) u v z du dv
  obtain ⟨t,ht⟩ := cancelEnds (n := n+1) (X := top A) (Z := top B) (Y := TopCat.of Y) (M := top M) (edgeMap a) (edgeMap b) E G (TopCat.ofHom f)
    (TopCat.ofHom g) (L := outer a) (R := outer b)
    (fun x => (hf x).trans (Prod.ext (h₀ x) rfl)) hg lo hi u.val v.val p q hp hq w hw dw
  obtain ⟨l,hl⟩ := reflectBoundary (n := n) (X := top M) (Y := TopCat.of Y) H R V p q dp dq t ht
  obtain ⟨r,hr,rl,rr,dr⟩ := assemble s (n := n+1) (Y := Y) f g h F hL hR hP hF u v z du p q l hp hq hl
  exact ⟨F,r,l,hL,hR,hP,hr,rl,rr,dr⟩

theorem stackCycles : SeamSpec.stackCycles := by
  intro A B M _ _ hm a b c d Y _ f g e h h₀ hf hg lo hi n T ends u v z du dv
  obtain ⟨s,_⟩ := buildStack hm a b c d
  exact ⟨s,stackCyclesOn A B M hm a b c d s f g e h h₀ hf hg lo hi (n := n) u v z du dv⟩
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open GEO12 TOP05.CollarSpec P202Specs.SingularChains LocalSpec.Singular
open LocalCoefficients.Singular PDSpec SeamSpec NormalMapSpec
open scoped Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

lemma intrinsic (A : Manifold) : Boundary A = bd A := by
  ext x
  let e := chartAt (TOP05.Collars.CSpace A) x
  have hr : Set.range A.model = SmoothManifolds.ModelData.modelSet A.dim A.kind := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      rw [A.inclusion]
      exact z.property
    · exact fun h => ⟨⟨y,h⟩,A.inclusion _⟩
  refine (SmoothManifolds.intrinsicBoundary_iff_chart A.presentation e
    (A.compatible (chart_mem_atlas _ _)) x (mem_chart_source _ _)).trans ?_
  rw [SmoothManifolds.mem_modelFace_iff_not_mem_interior]
  change _ ↔ A.model.IsBoundaryPoint x
  rw [A.model.isBoundaryPoint_iff_not_isInteriorPoint,ModelWithCorners.IsInteriorPoint,
    hr,TOP05.Collars.ext_value]

lemma send_id {X : TopCat.{0}} {n : ℕ} (c : Chains ℤ X n) :
    send (𝟙 X) n c = c := by
  unfold send
  rw [P202.SingularChains.chainMap_id]
  rfl

lemma localAgreement {A W : Manifold} (i : C(A,W)) (hi : Function.Injective i)
    {n : ℕ} {z : H (X := space A) (bd A) (n+1)}
    (u : cycles (X := space A) (bd A) (n+1)) (hu : cls u = z)
    (r : cycles (X := space W) (bd W) (n+1)) (D : Set W)
    (off : ∀ x : A, x ∉ bd A → i x ∉ bd W ∧ i x ∉ D)
    (hr : π (space W) D (n+1)
      (r.val - send (TopCat.ofHom i) (n+1) u.val) = 0) :
    LocalAgreement i z r := by
  intro x hx
  obtain ⟨hw,hD⟩ := off x hx
  refine ⟨hw,?_⟩
  intro v hv p q hp hpq
  let j : space A ⟶ space W := TopCat.ofHom i
  have hm : Set.MapsTo j (bd A) ({i x}ᶜ) := fun _ h e => hx (hi e ▸ h)
  have hm' : Set.MapsTo j ({x}ᶜ) ({i x}ᶜ) := fun _ h e => h (hi e)
  have hw' : Set.MapsTo (𝟙 (space W)) (bd W) ({i x}ᶜ) :=
    fun _ h e => hw ((show _ = i x from e) ▸ h)
  have hD' : Set.MapsTo (𝟙 (space W)) D ({i x}ᶜ) :=
    fun _ h e => hD ((show _ = i x from e) ▸ h)
  refine ⟨imageCycle _ hw' r,imageCycle j hm' q,send_id _,rfl,?_⟩
  have h₁ : cls (imageCycle _ hw' r) = cls (imageCycle j hm u) := by
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨0,?_⟩
    change diff (space W) _ _ 0 = π (space W) _ _
      (send (𝟙 (space W)) (n+1) r.val - send j (n+1) u.val)
    have ht := send_supported _ hD' _ hr
    rw [send_id] at ht
    rw [map_zero,send_id]
    exact ht.symm
  have h₂ : imageCycle j hm v = imageCycle j hm' p :=
    Subtype.ext (congrArg (send j (n+1)) hp.symm)
  exact h₁.trans ((imageClass j hm u v (hu.trans hv.symm)).trans
    ((congrArg cls h₂).trans (imageClass j hm' p q hpq)))

lemma moveBoundary {A : Manifold} {Y : TopCat.{0}} {n : ℕ} {D : Set Y}
    {f : space A ⟶ Y} {B E : Set (space A)} (he : B = E)
    (u : cycles B n) {z : H D n} (h : pairDegreeOne (A := B) (B := D) f (cls u) z) :
    ∃ v : cycles E n, v.val = u.val ∧ pairDegreeOne (A := E) (B := D) f (cls v) z := by
  subst E
  exact ⟨u,rfl,h⟩

lemma chooseCycle {A : Manifold} {Y : TopCat.{0}} {n : ℕ} {D : Set Y}
    {f : space A ⟶ Y} {z : H D n} {y : H (X := space A) (bd A) n}
    (h : pairDegreeOne (A := bd A) (B := D) f y z) :
    ∃ u : cycles (X := space A) (bd A) n,
      cls u = y ∧ pairDegreeOne (A := bd A) (B := D) f (cls u) z := by
  obtain ⟨u,_,hu,_⟩ := h.2
  exact ⟨u,hu,hu.symm ▸ h⟩

lemma stackPairsOn :
  ∀ (P : Manifold) {n : ℕ} {z : H (X := cylinder P) (ends P) (n+2)}
    (U V : PairMap (X := cylinder P) (ends P) (n+2) z)
    (M : Manifold) [CompactSpace M], Closed M →
  ∀ (a : Face M U.rep.M) (b : Face M V.rep.M) (c : Collar U.rep.M) (d : Collar V.rep.M)
    (s : Stack a b c d) (e : M ≃ₕ P) {g : C(M,P)} (h : Path e.toFun g),
    (∀ x, U.rep.f (edge a x) = (e x,1)) →
    (∀ x, V.rep.f (edge b x) = (g x,0)) →
    (∀ x ∈ outer a, (U.rep.f x).2 = 0) → (∀ x ∈ outer b, (V.rep.f x).2 = 1) →
    ∃ (F : C(s.W,P × I))
      (r : cycles (X := space s.W) (bd s.W) (n+2)),
      (∀ x, F (s.i x) = ((U.rep.f x).1,portion (U.rep.f x).2)) ∧
      (∀ x, F (s.j (s.shift x)) = ((V.rep.f x).1,last (V.rep.f x).2)) ∧
      (∀ t x, F (s.j (s.strip (t,x))) = (sweep h (t,x),middle t)) ∧
      LocalAgreement s.i U.rep.z r ∧ LocalAgreement s.j V.rep.z r ∧
      pairDegreeOne (X := space s.W) (Y := cylinder P) (A := bd s.W) (B := ends P)
        (TopCat.ofHom F) (cls r) z := by
  intro P n z U V M _ hm a b c d s e g h hf hg lo hi
  have cu : CompactSpace U.rep.M := U.rep.compact
  have cv : CompactSpace V.rep.M := V.rep.compact
  obtain ⟨u,hu,du⟩ := chooseCycle (A := U.rep.M) (Y := cylinder P) U.degree
  obtain ⟨v,hv,dv⟩ := chooseCycle (A := V.rep.M) (Y := cylinder P) V.degree
  obtain ⟨u',eu,du'⟩ := moveBoundary (A := U.rep.M) (Y := cylinder P)
    (intrinsic U.rep.M).symm u du
  obtain ⟨v',ev,dv'⟩ := moveBoundary (A := V.rep.M) (Y := cylinder P)
    (intrinsic V.rep.M).symm v dv
  have h₀ (x : M) : sweep h (0,x) = e x :=
    congrArg (fun k : C(M,P) => k x) (delay h).source
  have h₁ (x : M) : sweep h (1,x) = g x :=
    congrArg (fun k : C(M,P) => k x) (delay h).target
  obtain ⟨F,r,w,hL,hR,hP,_,rl,rr,dr⟩ := stackCyclesOn U.rep.M V.rep.M M hm a b c d s
    (Y := P.carrier) U.rep.f V.rep.f e (sweep h) h₀
    (fun x => (hf x).trans (Prod.ext (h₀ x).symm rfl))
    (fun x => (hg x).trans (Prod.ext (h₁ x).symm rfl)) lo hi
    (n := n) u' v' z du' dv'
  obtain ⟨r',er,dr'⟩ := moveBoundary (A := s.W) (Y := cylinder P) (intrinsic s.W) r dr
  refine ⟨F,r',hL,hR,hP,?_,?_,dr'⟩
  · apply localAgreement s.i s.left.2.injective u hu r' (Set.range s.j)
    · intro x hx
      rw [← intrinsic] at hx
      have no : s.i x ∉ Set.range s.j := by
        rintro ⟨y,hy⟩
        obtain ⟨t,ht,_⟩ := (s.seam x y).mp hy.symm
        exact hx (ht ▸ (a.incl t).property)
      refine ⟨?_,no⟩
      rw [← intrinsic,s.bd]
      rintro (⟨y,hy,eq⟩ | ⟨y,_,eq⟩)
      · exact hx (s.left.2.injective eq ▸ hy.1)
      · exact no ⟨y,eq⟩
    · rw [er,← eu]
      exact rl
  · apply localAgreement s.j s.right.2.injective v hv r' (Set.range s.i)
    · intro x hx
      rw [← intrinsic] at hx
      have no : s.j x ∉ Set.range s.i := by
        rintro ⟨y,hy⟩
        obtain ⟨t,_,ht⟩ := (s.seam y x).mp hy
        exact hx (ht ▸ (b.incl t).property)
      refine ⟨?_,no⟩
      rw [← intrinsic,s.bd]
      rintro (⟨y,_,eq⟩ | ⟨y,hy,eq⟩)
      · exact no ⟨y,eq⟩
      · exact hx (s.right.2.injective eq ▸ hy.1)
    · rw [er,← ev]
      exact rr

theorem stackPairs : SeamSpec.stackPairs := by
  intro P n z U V M _ hm a b c d e g h hf hg lo hi
  have : CompactSpace U.rep.M := U.rep.compact
  have : CompactSpace V.rep.M := V.rep.compact
  obtain ⟨s,_⟩ := buildStack hm a b c d
  exact ⟨s,stackPairsOn P U V M hm a b c d s e h hf hg lo hi⟩
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open JointTopology TOP05 TOP05.Transport GEO12 NormalSpec NormalMapSpec SeamSpec Bundle
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem reduceCylinder : SeamSpec.reduceCylinder := by
  intro Y _ _ _ _ D
  let y := Classical.arbitrary Y
  let n := D.rank (y,0)
  have hn (x : Y) : D.rank (x,0) = n :=
    PreconnectedSpace.constant inferInstance (D.rank.continuous.comp (start Y).continuous)
  let j : C(Y,Level D.rank n) :=
    ⟨fun x => ⟨(x,0),hn x⟩,(start Y).continuous.subtype_mk hn⟩
  let T := fun k => Classical.choice (moves D k)
  let E := (D.part n).pullback j
  let L : ∀ p : Y × I, D.Fiber p ≃ₗ[ℝ] E.E p.1 :=
    fun p => (travel D T p.1 p.2 0).trans (atLevel D n (j p.1))
  refine ⟨⟨E,L,?_⟩⟩
  intro Z _ p v
  let x := fun z => (p z).1
  let t := fun z => (p z).2
  let w := fun z => travel D T (x z) (t z) 0 (v z)
  have cx : Continuous x := p.continuous.fst
  have ct : Continuous t := p.continuous.snd
  have aux := level_cont D n (fun z => j (x z)) w
  constructor
  · intro h
    apply (inducing_pullbackTotalSpaceEmbedding (D.part n).F (D.part n).E j).continuous_iff.mpr
    exact cx.prodMk (aux.mp (travel_cont D T x t (fun _ => 0) v cx ct continuous_const h))
  · intro h
    have hw := aux.mpr ((Pullback.continuous_lift (D.part n).F (D.part n).E j).comp h)
    apply (travel_cont D T x (fun _ => 0) t w cx continuous_const ct hw).congr
    intro z
    apply congrArg (D.point (p z))
    rw [← travel_symm D T (x z) (t z) 0]
    exact LinearEquiv.symm_apply_apply _ _

theorem restrictNormal : SeamSpec.restrictNormal := by
  intro P n A R D X _ i W u
  let g := baseMap R i
  let B := D.model.pullback g
  let L : ∀ x, W.E x ≃ₗ[ℝ] B.E x := fun x =>
    ((u.equiv x).trans (R.b.iso (i x))).trans (D.equiv (R.f (i x)))
  have hf {Z : Type} [TopologicalSpace Z] (x : C(Z,X)) (v : ∀ z, W.E (x z)) :
      Continuous (fun z => (⟨x z,v z⟩ : W.Total)) ↔
        Continuous (fun z => (⟨g (x z),L (x z) (v z)⟩ : D.model.Total)) :=
    (u.families x v).trans ((SeamNormalGlue.idFamilies R.b rfl (i.comp x) (fun z => u.equiv (x z) (v z))).trans
      (D.families ⟨fun z => R.f (i (x z)),R.f.continuous.comp (i.continuous.comp x.continuous)⟩
        (fun z => R.b.iso (i (x z)) (u.equiv (x z) (v z)))))
  refine ⟨⟨L,?_,?_⟩,fun _ _ => rfl⟩
  · let x : C(W.Total,X) := ⟨W.proj,FiberBundle.continuous_proj W.F W.E⟩
    apply (inducing_pullbackTotalSpaceEmbedding D.model.F D.model.E g).continuous_iff.mpr
    exact x.continuous.prodMk ((hf x (fun z => z.2)).mp continuous_id)
  · let x : C(B.Total,X) := ⟨B.proj,FiberBundle.continuous_proj B.F B.E⟩
    apply (hf x (fun z => (L (x z)).symm z.2)).mpr
    simp only [LinearEquiv.apply_symm_apply]
    exact Pullback.continuous_lift D.model.F D.model.E g

theorem normalModel : SeamSpec.normalModel := by
  intro P _ _ n A R X _ i
  obtain ⟨D⟩ := reduceCylinder (Y := P.carrier) (stabilized A R.b.extra)
  let g := baseMap R i
  let W := D.model.pullback g
  let L : ∀ x, normal R.M R.b.emb (i x) ≃ₗ[ℝ] W.E x :=
    fun x => (R.b.iso (i x)).trans (D.equiv (R.f (i x)))
  refine ⟨D,⟨fun x => (L x).symm,?_⟩,fun x v => (L x).apply_symm_apply v⟩
  intro Z _ x v
  let w := fun z => (L (x z)).symm (v z)
  rw [SeamNormalGlue.idFamilies R.b rfl (i.comp x) w]
  let p : C(Z,P × I) := ⟨fun z => R.f (i (x z)),R.f.continuous.comp (i.continuous.comp x.continuous)⟩
  refine Iff.trans ?_ (D.families p (fun z => R.b.iso (i (x z)) (w z))).symm
  change _ ↔ Continuous (fun z => (⟨g (x z),L (x z) ((L (x z)).symm (v z))⟩ : D.model.Total))
  simp only [LinearEquiv.apply_symm_apply]
  constructor
  · exact fun h => (Pullback.continuous_lift D.model.F D.model.E g).comp h
  · exact fun h => (inducing_pullbackTotalSpaceEmbedding D.model.F D.model.E g).continuous_iff.mpr
      (x.continuous.prodMk h)
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open JointTopology TOP05 GEO12 NormalSpec NormalMapSpec SeamSpec BordismSpec Bundle
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] {T N Q : VBundle ℝ X} {d e : ℕ}

structure Decomposition (T N : VBundle ℝ X) (d : ℕ) where
  iso : ∀ x, (T.E x × N.E x) ≃ₗ[ℝ] V d
  cont : Continuous (fun z : (T.sum N).Total => iso z.1 z.2)

lemma Decomposition.read (L : Decomposition T N d) {Z : Type} [TopologicalSpace Z]
    (x : Z → X) (cx : Continuous x) (v : Z → V d) (cv : Continuous v) :
    Continuous (fun z => (⟨x z, (L.iso (x z)).symm (v z)⟩ : (T.sum N).Total)) := by
  let j : GrassSpec.Injection (T.sum N) d :=
    ⟨fun y => (L.iso y).toLinearMap,fun y => (L.iso y).injective,L.cont⟩
  apply Grassmann.reflects j _ cx
  exact cv.congr fun z => ((L.iso (x z)).apply_symm_apply (v z)).symm

def exchange (L : Decomposition T N d) (R : Decomposition T Q e) (x : X) :
    (N.E x × V e) ≃ₗ[ℝ] (Q.E x × V d) :=
  ((LinearEquiv.refl ℝ (N.E x)).prodCongr (R.iso x).symm).trans
    ((LinearEquiv.prodAssoc ℝ _ _ _).symm.trans
      ((LinearEquiv.prodComm ℝ _ _).trans
        ((LinearEquiv.refl ℝ _).prodCongr
          ((LinearEquiv.prodComm ℝ _ _).trans (L.iso x)))))

lemma exchangeCont (L : Decomposition T N d) (R : Decomposition T Q e) :
    Continuous (fun z : (N.sum (VBundle.trivial ℝ X e)).Total =>
      (⟨z.1,exchange L R z.1 z.2⟩ : (Q.sum (VBundle.trivial ℝ X d)).Total)) := by
  let B := VBundle.trivial ℝ X e
  let C := VBundle.trivial ℝ X d
  have h := (FiberBundle.Prod.isInducing_diag N.F N.E B.F B.E).continuous
  have cx : Continuous fun z : (N.sum B).Total => z.1 :=
    FiberBundle.continuous_proj _ _
  have cv : Continuous fun z : (N.sum B).Total => (z.2.2 : V e) :=
    ((Trivial.homeomorphProd X (V e)).continuous.comp h.snd).snd
  have a := R.read _ cx _ cv
  have b := (FiberBundle.Prod.isInducing_diag T.F T.E Q.F Q.E).continuous.comp a
  have c : Continuous (fun z : (N.sum B).Total =>
      (⟨z.1,(((R.iso z.1).symm z.2.2).1,z.2.1)⟩ : (T.sum N).Total)) :=
    (FiberBundle.Prod.isInducing_diag T.F T.E N.F N.E).continuous_iff.mpr
      (b.fst.prodMk h.fst)
  apply (FiberBundle.Prod.isInducing_diag Q.F Q.E C.F C.E).continuous_iff.mpr
  exact b.snd.prodMk ((Trivial.homeomorphProd X (V d)).symm.continuous.comp
    (cx.prodMk (L.cont.comp c)))

def exchangeIso (L : Decomposition T N d) (R : Decomposition T Q e) :
    (N.sum (VBundle.trivial ℝ X e)).Iso (Q.sum (VBundle.trivial ℝ X d)) where
  equiv := exchange L R
  continuous := exchangeCont L R
  continuous_inv := exchangeCont R L

open SeamFrames (tangentEquiv)
open SeamNormalGlue (tangentBundleData)

lemma readTangent {A W : Manifold} [CompactSpace W] {i : C(A,W)} (hi : Embedding A W i)
    (hd : W.dim = A.dim) (x : C(X,A)) (v : ∀ z, Tangent W (i (x z)))
    (hv : Continuous (fun z => (⟨i (x z),v z⟩ : TangentBundle W.model W))) :
    Continuous (fun z => (⟨x z,(tangentEquiv hi hd (x z)).symm (v z)⟩ :
      TangentBundle A.model A)) := by
  obtain ⟨k,u,hu⟩ := NormalBundles.embedding W
  let J : GrassSpec.Injection (tangentBundleData A) k :=
    ⟨fun y => (derivative W u (i y)).comp (tangentEquiv hi hd y).toLinearMap,
      fun y => (hu.2.2 _).comp (tangentEquiv hi hd y).injective,
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,V k)).continuous.snd.comp
        (hu.1.continuous_tangentMap (by simp))).comp
        (hi.1.1.continuous_tangentMap (by simp))⟩
  apply Grassmann.reflects J _ x.continuous
  have c := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,V k)).continuous.snd.comp
    (hu.1.continuous_tangentMap (by simp))).comp hv
  exact c.congr fun z => congrArg (derivative W u (i (x z)))
    ((tangentEquiv hi hd (x z)).apply_symm_apply (v z)).symm

lemma decompose {P W : Manifold} [CompactSpace W] {n : ℕ} {A : Oriented (cylinder P)}
    (R : Representative n A) (x : C(X,R.M))
    (u : NormalCoordinates R x N) {i : C(R.M,W)} (hi : Embedding R.M W i)
    (hd : W.dim = R.M.dim) :
    ∃ L : Decomposition ((tangentBundleData W).pullback (i.comp x)) N R.b.ambient,
      ∀ z a b, L.iso z (tangentEquiv hi hd (x z) a,b) =
        derivative R.M R.b.emb (x z) a + (u.equiv z b).val := by
  have : CompactSpace R.M := R.compact
  choose l hl using ((NormalBundles.ambient R.M).2 _ _ R.b.regular).2
  let T := (tangentBundleData W).pullback (i.comp x)
  let D := T.sum N
  let L := fun z => (((tangentEquiv hi hd (x z)).symm).prodCongr (u.equiv z)).trans (l (x z))
  refine ⟨⟨L,?_⟩,?_⟩
  · let p : C(D.Total,X) := ⟨D.proj,FiberBundle.continuous_proj D.F D.E⟩
    have h := (FiberBundle.Prod.isInducing_diag T.F T.E N.F N.E).continuous
    have ct := readTangent hi hd (x.comp p) (fun z => z.2.1)
      ((Pullback.continuous_lift (tangentBundleData W).F (tangentBundleData W).E (i.comp x)).comp h.fst)
    have cn := (u.families p (fun z => z.2.2)).mp h.snd
    have c := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,V R.b.ambient)).continuous.snd.comp
      (R.b.regular.1.continuous_tangentMap (by simp))).comp ct
    exact (c.add cn).congr fun z => (hl _ _ _).symm
  · intro z a b
    change l (x z) ((tangentEquiv hi hd (x z)).symm (tangentEquiv hi hd (x z) a),u.equiv z b) = _
    rw [LinearEquiv.symm_apply_apply,hl]

lemma sharedTangent {P W : Manifold} [CompactSpace W] {n : ℕ} {A : Oriented (cylinder P)}
    (R : Representative n A) (x : C(X,R.M))
    (u : NormalCoordinates R x N) {i : C(R.M,W)} (hi : Embedding R.M W i)
    (hd : W.dim = R.M.dim) (p : C(X,W)) (hp : i.comp x = p) :
    ∃ L : Decomposition ((tangentBundleData W).pullback p) N R.b.ambient,
      ∀ z (a : Tangent R.M (x z)), ∃ t : Tangent W (p z),
        tangentMap R.M.model W.model i ⟨x z,a⟩ = ⟨p z,t⟩ ∧
        ∀ b, L.iso z (t,b) =
          derivative R.M R.b.emb (x z) a + (u.equiv z b).val := by
  subst p
  obtain ⟨L,hL⟩ := decompose R x u hi hd
  exact ⟨L,fun z a => ⟨tangentEquiv hi hd (x z) a,rfl,hL z a⟩⟩

lemma exchangeApply (L : Decomposition T N d) (R : Decomposition T Q e)
    (x : X) (t : T.E x) (v : N.E x) (w : Q.E x) :
    (exchangeIso L R).equiv x (v,R.iso x (t,w)) = (w,L.iso x (t,v)) := by
  change (((R.iso x).symm (R.iso x (t,w))).2,
    L.iso x (((R.iso x).symm (R.iso x (t,w))).1,v)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem stableComparison : SeamSpec.stableComparison := by
  intro P W _ _ _ n A B R S X _ x y i j hi hj hd he
  obtain ⟨D,u,hu⟩ := normalModel R x
  obtain ⟨E,v,hv⟩ := normalModel S y
  obtain ⟨L,hL⟩ := sharedTangent R x u hi (hd.trans R.dim.symm) (j.comp y) he
  obtain ⟨K,hK⟩ := sharedTangent S y v hj (hd.trans S.dim.symm) (j.comp y) rfl
  refine ⟨D,E,exchangeIso L K,?_⟩
  intro z a b hab r s
  obtain ⟨t,ht,lt⟩ := hL z a
  obtain ⟨q,hq,kq⟩ := hK z b
  have eq : t = q := TotalSpace.mk_injective _ (ht.symm.trans (hab.trans hq))
  subst q
  obtain ⟨r,rfl⟩ := (u.equiv z).surjective r
  obtain ⟨s,rfl⟩ := (v.equiv z).surjective s
  rw [hu,hv,← lt r,← kq s]
  exact exchangeApply L K z t r s
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open JointTopology Bundle SeamSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

open SeamFrames (composeIso padIso padPull)

theorem paddedTransition : SeamSpec.paddedTransition := by
  rintro X Y _ _ _ _ _ _ f g ⟨e,rfl⟩ h A B d m k L
  let l := composeIso (padIso (padPull A e.toFun d) k)
    (padPull (A.sum (VBundle.trivial ℝ Y d)) e.toFun k)
  let r := composeIso (padIso (composeIso L (padPull B g m)) k)
    (padPull (B.sum (VBundle.trivial ℝ Y m)) g k)
  exact transition e h (paddedModel (A.pullback e.toFun) d k)
    (paddedModel A d k) (paddedModel B m k) l r
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open TOP05 GEO12 NormalSpec NormalMapSpec SeamSpec BordismSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open SeamFrames (evenAmbient)

theorem normalTransition : SeamSpec.normalTransition := by
  intro P W _ _ _ n A B R S X _ _ _ x y i j hi hj hd he eq h
  obtain ⟨D,E,L,hL⟩ := stableComparison R S x y i j hi hj hd he
  obtain ⟨d,u,h₀,h₁⟩ := paddedTransition eq h D.model E.model S.b.ambient R.b.ambient n L
  refine ⟨evenAmbient R,evenAmbient S,D,E,d,u,h₀,?_⟩
  intro z a b hab v w c
  refine (h₁ z ((D.equiv (R.f (x z)) (R.b.iso (x z) v),
    derivative S.M S.b.emb (y z) b + w.val),c)).trans ?_
  exact congrArg (fun t => (⟨baseMap S y z,(t,c)⟩ :
    (paddedModel E.model R.b.ambient n).Total)) (hL z a b hab v w)
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open GEO12 TOP05.CollarSpec SeamSpec SmoothManifolds.CollarData
open SeamNormalGlue (half retractTime)
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {Y P : Manifold}

def halfHeight (r : I) : I :=
  ⟨r.val/2,by constructor <;> linarith [r.property.1,r.property.2]⟩

def weight (r : I) : I :=
  ⟨min 1 (2-2*r.val),le_min zero_le_one (by linarith [r.property.2]),min_le_left _ _⟩

/-- In the inner quarter the base slides to the boundary while the height
becomes the inward collar time or its reflection. Both changes die off by
the half collar. -/
def bandMap (k : Collar Y) (f : C(Y,P × I)) (q : Boundary Y) (r t : I) : P × I :=
  ((f (atTime k q (half (retractTime t r)))).1,
    Icc.convexComb (f (atTime k q (half r))).2
      (Icc.convexComb (halfHeight r) (unitInterval.symm (halfHeight r)) (f q.val).2)
      (t * weight r))

lemma bandContinuous (k : Collar Y) (f : C(Y,P × I)) :
    Continuous fun p : (Boundary Y × I) × I => bandMap k f p.1.1 p.1.2 p.2 := by
  have ca : Continuous (fun p : Boundary Y × CollarTime => atTime k p.1 p.2) :=
    continuous_subtype_val.comp k.toHomeomorph.continuous
  have ch : Continuous half := by unfold half; fun_prop
  have cr : Continuous (fun p : I × I => retractTime p.1 p.2) := by unfold retractTime; fun_prop
  have cw : Continuous weight := by unfold weight; fun_prop
  have ce : Continuous halfHeight := by unfold halfHeight; fun_prop
  have hs := unitInterval.continuous_symm
  have ci := Icc.continuous_convexComb_prod (a := 0) (b := 1)
  refine Continuous.prodMk (f.continuous.comp (ca.comp
    (continuous_fst.fst.prodMk (ch.comp (cr.comp
      (continuous_snd.prodMk continuous_fst.snd)))))).fst ?_
  exact ci.comp ((f.continuous.comp (ca.comp
    (continuous_fst.fst.prodMk (ch.comp continuous_fst.snd)))).snd.prodMk
    ((ci.comp ((ce.comp continuous_fst.snd).prodMk
      ((hs.comp (ce.comp continuous_fst.snd)).prodMk
        (f.continuous.comp (continuous_subtype_val.comp continuous_fst.fst)).snd))).prodMk
          (continuous_snd.mul (cw.comp continuous_fst.snd))))

lemma bandEndpoints (k : Collar Y) (f : C(Y,P × I)) (q : Boundary Y) (t : I) :
    bandMap k f q 0 t = f q.val ∧ bandMap k f q 1 t = f (atTime k q (half 1)) ∧
    bandMap k f q t 0 = f (atTime k q (half t)) := by
  have e : half 0 = timeZero := Subtype.ext (by norm_num [half,timeZero])
  have e' : halfHeight 0 = 0 := Subtype.ext (by norm_num [halfHeight])
  have a : retractTime t 0 = 0 := Subtype.ext (by norm_num [retractTime])
  have b : retractTime t 1 = 1 := Subtype.ext (by norm_num [retractTime])
  have c : retractTime 0 t = t := Subtype.ext (by norm_num [retractTime])
  have w : weight 1 = 0 := Subtype.ext (by norm_num [weight])
  have z : atTime k q timeZero = q.val := k.zero_section q
  simp only [bandMap,a,b,c,e,e',w,z,unitInterval.symm_zero,Icc.convexComb_zero_one,
    Icc.convexComb_eq,mul_zero,zero_mul,Icc.convexComb_zero,Prod.mk.eta,and_self]

lemma collarHomotopy [CompactSpace Y] (k : Collar Y) (f : C(Y,P × I)) :
    ∃ H : C(I × Y,P × I), (∀ x, H (0,x) = f x) ∧
      (∀ t x, untouched k x → H (t,x) = f x) ∧
      ∀ (q : Boundary Y) (t : CollarTime), t.val < 1/4 →
        (H (1,atTime k q t)).1 = (f q.val).1 ∧
        ((f q.val).2 = 0 → (H (1,atTime k q t)).2.val = t.val) ∧
        ((f q.val).2 = 1 → (H (1,atTime k q t)).2.val = 1 - t.val) := by
  have : CompactSpace (Boundary Y) := isCompact_iff_compactSpace.mp
    (SmoothManifolds.isClosed_intrinsicBoundary Y.presentation).isCompact
  let B := fun p : Boundary Y × CollarTime => atTime k p.1 p.2
  have hb : Topology.IsOpenEmbedding B := k.isOpen_neighborhood.isOpenEmbedding_subtypeVal.comp
    k.toHomeomorph.isOpenEmbedding
  let U := B '' {p | p.2.val < 1/2}
  have hU : IsOpen U := hb.isOpenMap _ (isOpen_lt (continuous_subtype_val.comp continuous_snd)
    continuous_const)
  let K := Uᶜ
  have : CompactSpace K := isCompact_iff_compactSpace.mp hU.isClosed_compl.isCompact
  let i : C(Boundary Y × I,Y) := ⟨fun p => B (p.1,half p.2),
    hb.continuous.comp (continuous_fst.prodMk (by unfold half; fun_prop))⟩
  let j : C(K,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  have inj : Function.Injective i := by
    rintro ⟨x,r⟩ ⟨y,s⟩ e
    have eq : (x,half r) = (y,half s) := hb.injective e
    have et : r.val/2 = s.val/2 := congrArg (fun p => p.2.val) eq
    exact Prod.ext (show x = y from congrArg Prod.fst eq) (Subtype.ext (show r.val = s.val by linarith))
  have cov : range i ∪ range j = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases h : y ∈ U
    · obtain ⟨⟨x,t⟩,ht,rfl⟩ := h
      change t.val < 1/2 at ht
      let r : I := ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
      have e : half r = t := Subtype.ext (show 2*t.val/2 = t.val by ring)
      exact Or.inl ⟨(x,r),congrArg (fun w => atTime k x w) e⟩
    · exact Or.inr ⟨⟨y,h⟩,rfl⟩
  let g : C((Boundary Y × I) × I,P × I) :=
    ⟨fun p => bandMap k f p.1.1 p.1.2 p.2,bandContinuous k f⟩
  let l : C(K × I,P × I) := f.comp (j.comp ContinuousMap.fst)
  obtain ⟨D,hD,hK⟩ := paste i j inj Subtype.val_injective cov g.curry l.curry (by
    rintro ⟨x,r⟩ y eq
    have h : ¬r.val/2 < 1/2 := fun h => y.property ⟨(x,half r),h,eq⟩
    have hr : r = 1 := Subtype.ext (show r.val = 1 by linarith [r.property.2])
    subst r
    ext1 t
    exact (bandEndpoints k f x t).2.1.trans (congrArg f eq))
  let H : C(I × Y,P × I) := D.uncurry.comp ⟨Prod.swap,continuous_swap⟩
  have onB (t : I) (q : Boundary Y) (r : I) :
      H (t,atTime k q (half r)) = bandMap k f q r t :=
    congrArg (fun a : C(I,P × I) => a t) (hD (q,r))
  have off (t : I) (x : Y) (hx : x ∉ U) : H (t,x) = f x :=
    congrArg (fun a : C(I,P × I) => a t) (hK ⟨x,hx⟩)
  refine ⟨H,?_,?_,?_⟩
  · intro x
    have hx : x ∈ range i ∪ range j := by rw [cov]; trivial
    rcases hx with ⟨⟨q,r⟩,rfl⟩|⟨y,rfl⟩
    · exact (onB 0 q r).trans (bandEndpoints k f q r).2.2
    · exact off 0 _ y.property
  · rintro t x (hx|hx)
    · let q : Boundary Y := ⟨x,hx⟩
      have e : atTime k q (half 0) = x := by
        rw [show half 0 = timeZero from Subtype.ext (by norm_num [half,timeZero])]
        exact k.zero_section q
      exact (congrArg (fun y => H (t,y)) e.symm).trans
        ((onB t q 0).trans (bandEndpoints k f q t).1)
    · exact off t x hx
  · intro q t ht
    let r : I := ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
    have hr : half r = t := Subtype.ext (show 2*t.val/2 = t.val by ring)
    have he : (halfHeight r).val = t.val := show 2*t.val/2 = t.val by ring
    have h : r.val < 1/2 := show 2*t.val < 1/2 by linarith
    have hw : weight r = 1 := Subtype.ext (min_eq_left (by linarith : 1 ≤ 2-2*r.val))
    have hu : retractTime 1 r = 0 := by
      apply Subtype.ext
      norm_num [retractTime,max_eq_left (show 2*r.val-1 ≤ 0 by linarith)]
    have eq := onB 1 q r
    rw [hr,bandMap,hu,hw,one_mul,Icc.convexComb_one,
        show half 0 = timeZero from Subtype.ext (by norm_num [half,timeZero]),
        show atTime k q timeZero = q.val from k.zero_section q] at eq
    rw [eq]
    exact ⟨rfl,fun h0 => by rw [h0,Icc.convexComb_zero]; exact he,
      fun h1 => by rw [h1,Icc.convexComb_one]; exact congrArg (1 - ·) he⟩
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open JointTopology JointTopology.Bundles JointTopology.Grid Bundle
open TOP05 TOP05.PlaneBundle TOP05.Transport GEO12 NormalSpec NormalMapSpec
open BordismSpec SeamSpec SeamFrames
open SeamNormalGlue (orderResize relativeSign idFamilies signPair signCancel)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
variable {P : Manifold} {n : ℕ} {A : Oriented (cylinder P)}

/-- Bundle transport with the identity over every stationary path. -/
lemma movesAlong {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (D : JointTopology.VBundle ℝ Y) (f : C(X,Y)) (H : C(I × X,Y)) (h : ∀ x, H (0,x) = f x) :
    ∃ L : ∀ (t : I) x, D.E (f x) ≃ₗ[ℝ] D.E (H (t,x)),
      (∀ t x, t = 0 ∨ (∀ s, H (s,x) = f x) → ∀ v,
        (⟨H (t,x),L t x v⟩ : D.Total) = ⟨f x,v⟩) ∧
      ∀ {Z : Type} [TopologicalSpace Z] (p : C(Z,I × X)) (v : ∀ z, D.E (f (p z).2)),
        Continuous (fun z => (⟨f (p z).2,v z⟩ : D.Total)) ↔
        Continuous (fun z => (⟨H (p z),L (p z).1 (p z).2 (v z)⟩ : D.Total)) := by
  let c := trivializationAt D.F D.E
  have num : NumerableBy (fun U => ∃ e : Trivialization D.F D.proj,
      e.IsLinear ℝ ∧ U ⊆ e.baseSet) :=
    ⟨_,fun x => (c x).baseSet,paracompactNumerable _
      (fun x => (c x).open_baseSet) (fun x => ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩),
      fun x => ⟨c x,inferInstance,Set.Subset.rfl⟩⟩
  let G : C(X × I,Y) := H.comp ⟨Prod.swap,continuous_swap⟩
  obtain ⟨T⟩ := ((Covering.vector.{0,0} D num).1.1 G).1
  have eq : f = H.curry 0 := ContinuousMap.ext fun x => (h x).symm
  subst f
  let L (t : I) (x : X) : D.E (H (0,x)) ≃ₗ[ℝ] D.E (H (t,x)) :=
    { toEquiv := (T.move x 0 t).toEquiv
      map_add' := fun v w => T.respects x 0 t none v w
      map_smul' := fun r v => T.respects x 0 t (some ⟨r⟩) v v }
  refine ⟨L,?_,?_⟩
  · rintro t x (rfl|hs) v
    · exact congrArg (fun w => (⟨H (0,x),w⟩ : D.Total)) (T.same x 0 v)
    · exact T.stationary x (fun s t => (hs s).trans (hs t).symm) 0 t v
  · intro Z _ p v
    constructor
    · exact T.joint (fun z => (p z).2) (fun _ => 0) (fun z => (p z).1) v
        p.continuous.snd continuous_const p.continuous.fst
    · intro hv
      apply (T.joint (fun z => (p z).2) (fun z => (p z).1) (fun _ => 0)
        (fun z => L (p z).1 (p z).2 (v z)) p.continuous.snd p.continuous.fst continuous_const hv).congr
      intro z
      refine congrArg (fun w => (⟨H (0,(p z).2),w⟩ : D.Total)) ?_
      rw [← T.reverse]
      exact (T.move _ _ _).symm_apply_apply _

lemma uniformAmbient (R : Representative n A) (p : cylinder P) :
    R.b.ambient = R.M.dim + ((A.bundle.part (A.bundle.rank p)).rank + R.b.extra) := by
  rw [A.bundle.dimension,R.dim,R.size]

/-- Compare the old and new ordered normal frames in the fixed normal
space at x. Transporting a frame along the target track keeps its sign. -/
lemma trackSign (R : Representative n A) (D : Red R) (a : Ordered R D)
    (x : R.M) (p : cylinder P)
    (l : normal R.M R.b.emb x ≃ₗ[ℝ] (stabilized A R.b.extra).Fiber p)
    (pos : ∀ g : D.model.F ≃ₗ[ℝ] normal R.M R.b.emb x,
      Positive a.ori p.1 (g.trans (l.trans (D.equiv p))) ↔
      Positive a.ori (R.f x).1 (g.trans ((R.b.iso x).trans (D.equiv (R.f x)))))
    (b : Frame R.M x) :
    R.o.sign x b * chartSign A p =
      polarity (ordered (uniformAmbient R p) (derivative R.M R.b.emb x) b
        (((blockFrame A R.b.extra p).map l.symm).reindex finSumFinEquiv)).det := by
  have : CompactSpace R.M := R.compact
  have sz : R.b.ambient = R.M.dim + a.r := (R.b.size x).trans (congrArg _ (a.size _))
  obtain ⟨s,unit,ord,ch,_⟩ := (NormalBundles.induced R.M R.o _ _ R.b.regular).1 a.r sz
  let c := (nc R x).reindex (finCongr (a.size (R.f x)))
  let v := (((blockFrame A R.b.extra p).map l.symm).reindex finSumFinEquiv).reindex
    (finCongr (a.size p))
  have old : s x c = chartSign A (R.f x) := by
    have e := R.b.tangentFirst x b
    change R.o.sign x b * chartSign A (R.f x) =
      polarity (ordered (R.b.size x) (derivative R.M R.b.emb x) b (nc R x)).det at e
    rw [orderResize _ _ (a.size (R.f x))] at e
    have nz : R.o.sign x b ≠ 0 := by
      intro hz
      simpa [hz] using R.o.unit x b
    exact mul_left_cancel₀ nz ((ord x b c).trans e.symm)
  let g := a.basis.equiv v (Equiv.refl _)
  have now : g.trans (l.trans (D.equiv p)) = normalFrame R D a p := by
    apply LinearEquiv.toLinearMap_injective
    apply a.basis.ext
    intro i
    simp [g,v,normalFrame,refFrame]
    exact congrArg (D.equiv p) (l.apply_symm_apply _)
  let m := (R.b.iso x).trans (D.equiv (R.f x))
  have test := relativeSign D.model a.ori (R.f x).1 a.basis c m (chartSign A (R.f x))
    (chartUnit _) (normalFrame R D a (R.f x)) (by
      intro i
      simp only [c,Module.Basis.reindex_apply,finCongr_symm,finCongr_apply]
      exact normalCol R D a x i) (a.sign _) (g.trans m)
  have ev : a.basis.map ((g.trans m).trans m.symm) = v := by
    ext i
    simp [g]
  have sg := (pos g).trans test
  rw [now,ev] at sg
  have eq : chartSign A p = s x v := by
    rw [signPair (chartUnit _) (unit x v),ch x c v,old,signCancel
      (show |polarity (c.toMatrix v).det| = 1 by unfold polarity; split <;> simp)
      (chartUnit _)]
    exact (a.sign p).symm.trans sg
  rw [orderResize _ _ (a.size p),eq]
  exact ord x b v
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open JointTopology TOP05 TOP05.PlaneBundle TOP05.Transport GEO12 NormalSpec NormalMapSpec
open BordismSpec SeamSpec SeamFrames TOP05.CollarSpec PDSpec
open SeamNormalGlue (idFamilies)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800
variable {P : Manifold} {n : ℕ} {A : Oriented (cylinder P)}

lemma modelEquality {K : PlaneBundle ℝ (P × I)} (D : Reduction K)
    {p q : P × I} (h : p = q) {v : K.Fiber p} {w : K.Fiber q}
    (e : (⟨p.1,D.equiv p v⟩ : D.model.Total) = ⟨q.1,D.equiv q w⟩) :
    K.point p v = K.point q w := by
  subst q
  exact congrArg (K.point p) ((D.equiv p).injective (Bundle.TotalSpace.mk_injective _ e))

theorem adjust : SeamSpec.adjust := by
  intro P _ _ n A R k
  have : CompactSpace R.M := R.compact
  obtain ⟨H,h₀,hf,hp⟩ := collarHomotopy k R.f
  obtain ⟨D⟩ := reduceCylinder (Y := P.carrier) (stabilized A R.b.extra)
  obtain ⟨a⟩ := orientReduction R D
  let f : C(R.M,P) := ContinuousMap.fst.comp R.f
  let G : C(I × R.M,P) := ContinuousMap.fst.comp H
  obtain ⟨L,fix,cont⟩ := movesAlong D.model f G (fun x => congrArg Prod.fst (h₀ x))
  let m := fun x => (R.b.iso x).trans (D.equiv (R.f x))
  let e := fun t x => ((m x).trans (L t x)).trans (D.equiv (H (t,x))).symm
  have read (t : I) (x : R.M) (v : normal R.M R.b.emb x) :
      (⟨G (t,x),L t x (m x v)⟩ : D.model.Total) =
        ⟨(H (t,x)).1,D.equiv (H (t,x)) (e t x v)⟩ :=
    congrArg (fun w => (⟨(H (t,x)).1,w⟩ : D.model.Total))
      ((D.equiv _).apply_symm_apply _).symm
  refine ⟨⟨H,h₀,hf,hp,e,?_,?_,uniformAmbient R,?_⟩⟩
  · intro t x hx v
    apply modelEquality D (show H (t,x) = R.f x from
      hx.elim (fun ht => ht.symm ▸ h₀ x) (hf t x))
    exact (read t x v).symm.trans (fix t x (hx.imp_right
      (fun h s => congrArg Prod.fst (hf s x h))) _)
  · intro Z _ p v
    let x : C(Z,R.M) := ContinuousMap.snd.comp p
    have before := (idFamilies R.b rfl x v).trans
      (D.families (R.f.comp x) (fun z => R.b.iso (x z) (v z)))
    refine before.trans ((cont p (fun z => m (x z) (v z))).trans (Iff.trans ?_
      (D.families (H.comp p) (fun z => e (p z).1 (p z).2 (v z))).symm))
    exact (congrArg Continuous (funext fun z => read (p z).1 (p z).2 (v z))).to_iff
  · intro t x b
    apply trackSign R D a x _ _ _ b
    intro g
    let F := fun s => g.trans ((e s x).trans (D.equiv (H (s,x))))
    have c : Continuous fun s => G (s,x) :=
      G.continuous.comp (continuous_id.prodMk continuous_const)
    have cc (v) : Continuous fun s => (⟨G (s,x),F s v⟩ : D.model.Total) := by
      let p : C(I,I × R.M) := ⟨fun s => (s,x),continuous_id.prodMk continuous_const⟩
      exact ((cont p (fun _ => m x (g v))).mp
        (continuous_const (y := (⟨f x,m x (g v)⟩ : D.model.Total)))).congr
          (fun s => read s x (g v))
    refine (frame_constant a.ori _ c F cc t).trans
      (sameSign a.ori (congrArg Prod.fst (h₀ x)) _ _ ?_)
    exact fun v => (read 0 x (g v)).symm.trans (fix 0 x (.inl rfl) _)

variable {R : Representative n A} {k : CollarSpec.Collar R.M}

/-- Each time slice is an actual normal representative, with the same
embedding and the same relative fundamental class. -/
def sliceRep (C : Adjustment R k) (t : I) : Representative n A := by
  let f : C(R.M,P × I) := C.H.curry t
  let B := (stabilized A R.b.extra).pullback f
  let U := {z : R.M × V R.b.ambient // z.2 ∈ normal R.M R.b.emb z.1}
  have forward : Continuous (fun p : U =>
      (stabilized A R.b.extra).point (f p.val.1) (C.iso t p.val.1 ⟨p.val.2,p.property⟩)) :=
    (C.families (Z := U) ⟨fun p => (t,p.val.1),continuous_const.prodMk continuous_subtype_val.fst⟩
      (fun p => ⟨p.val.2,p.property⟩)).mp continuous_subtype_val.snd
  have inverse : Continuous (fun p : B.Total =>
      ((C.iso t (B.proj p)).symm (B.vector p)).val) := by
    let x : C(B.Total,I × R.M) := ⟨fun p => (t,B.proj p),continuous_const.prodMk (proj_cont B)⟩
    apply (C.families x (fun p => (C.iso t (B.proj p)).symm (B.vector p))).mpr
    have cp := (pull_cont (stabilized A R.b.extra) f B.proj (proj_cont B) B.vector).mp (taut B)
    exact cp.congr fun p => congrArg ((stabilized A R.b.extra).point (f (B.proj p)))
      ((C.iso _ _).apply_symm_apply _).symm
  let J : Identification R.M R.o A f :=
    ⟨_,R.b.emb,R.b.regular,R.b.extra,fun x => C.size (f x),C.iso t,forward,inverse,C.oriented t⟩
  exact ⟨R.M,R.dim,R.compact,R.o,f,J,R.size,R.evenRank,R.emptyStage,R.z,R.fundamental⟩

def adjustedPair {z : PDSpec.H (X := cylinder P) (ends P) (n+1)}
    (U : PairMap (X := cylinder P) (ends P) (n+1) z)
    {c : CollarSpec.Collar U.rep.M} (C : Adjustment U.rep c) :
    PairMap (X := cylinder P) (ends P) (n+1) z := by
  refine ⟨U.ξ,sliceRep C 1,?_⟩
  let f : space U.rep.M ⟶ cylinder P := TopCat.ofHom U.rep.f
  let g : space U.rep.M ⟶ cylinder P := TopCat.ofHom (C.H.curry 1)
  let H : TopCat.Homotopy f g := ⟨C.H,C.start,fun _ => rfl⟩
  have rel (t : I) (x : U.rep.M) (h : x ∈ bd U.rep.M) : H (t,x) ∈ ends P := by
    rw [← intrinsic] at h
    change C.H (t,x) ∈ ends P
    rw [C.fixed t x (.inl h)]
    exact U.degree.1 ((intrinsic U.rep.M) ▸ h)
  have hg : Set.MapsTo g (bd U.rep.M) (ends P) := fun x hx => rel 1 x hx
  obtain ⟨hf,u,v,hu,hv,eq⟩ := U.degree
  refine ⟨hg,u,imageCycle g hg u,hu,?_,rfl⟩
  exact (imagePrism (n := n) hf hg H rel u).trans
    ((congrArg cls (show imageCycle f hf u = v from Subtype.ext eq)).trans hv)
end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open JointTopology GEO12 TOP05 TOP05.CollarSpec NormalSpec NormalMapSpec BordismSpec
open SeamSpec PDSpec SeamFrames
open SeamNormalGlue (Compression NormalProduct ProductEnd)
open TOP05.PlaneBundle
open TOP05.Transport (Positive)
open scoped Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
variable {P M : Manifold} {n : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}

lemma paddedSignOf (R : Representative n A) (D : Red R) (a : Ordered R D)
    (d : ℕ) (o : FrameOrientation (paddedModel D.model d n)) (h : Padded R D a d o) :
    PaddedSign A R.b.extra d n D (padBasis R D a d) o := by
  intro p
  let u := (a.size p).symm
  let v := congrArg (· + d) u
  let w := congrArg (· + n) v
  refine ⟨w,?_⟩
  let b := refFrame R D p
  have e : a.basis.equiv b (finCongr u) = normalFrame R D a p := by
    apply LinearEquiv.toLinearMap_injective
    apply a.basis.ext
    intro i
    simp [normalFrame,b]
  have eq : (padBasis R D a d).equiv (appendBasis (appendBasis b d) n) (finCongr w) =
      (((normalFrame R D a p).prodCongr (LinearEquiv.refl ℝ (V d))).prodCongr
        (LinearEquiv.refl ℝ (V n))) := by
    refine (appendCongr (k := n) (appendBasis a.basis d) (appendBasis b d) v).trans ?_
    rw [← e]
    exact congrArg (fun q => q.prodCongr (LinearEquiv.refl ℝ (V n)))
      (appendCongr (k := d) a.basis b u)
  exact (congrArg (Positive o p.1) eq).to_iff.trans
    ((h p.1 (normalFrame R D a p)).trans (a.sign p))

variable [CompactSpace M]

/-- Read the comparison in the independent, ordered cylinder coordinates.
No representatives are replaced at the joins. -/
lemma recordMatching (U : Adjustment R c) (V' : Adjustment S d) (s : Stack a b c d)
    (h : Path (adjustedFace U a) (adjustedFace V' b))
    {F : C(s.W,P × I)} {o : GEO12.Orientation s.W}
    (T : TransportData (sliceRep U 1) (sliceRep V' 1) (onFace a) (onFace b) s.i s.j h)
    (G : SeamNormalGlue.Realization (R := sliceRep U 1) (S := sliceRep V' 1)
      (s := s) (h := h) T F o)
    (left : NormalProduct T G a c s.i) (right : NormalProduct T G b d s.j) :
    Nonempty (Matched U V' s h G.J) := by
  let L := sliceRep U 1
  let K := sliceRep V' 1
  let D : ProductModel (paddedModel T.E.model R.b.ambient n)
      (padBasis K T.E T.b R.b.ambient) T.right G.m G.D.ξ G.J.extra :=
    ⟨G.D.extra,G.stage,G.D.eqv,G.D.families,G.D.size,G.D.sign⟩
  let f := fun y (v : normal s.W G.u (s.j y)) => (G.collapse.move (1,y) v).val
  have path : Across s G.u f :=
    ⟨G.collapse.path,G.collapse.start,G.collapse.shifted,G.collapse.band,G.collapse.fixed,
      G.collapse.move,G.collapse.initial,fun _ _ => rfl,G.collapse.stationary,G.collapse.families⟩
  exact ⟨⟨T.evenS,T.evenR,T.D,T.E,_,_,padBasis L T.D T.a S.b.ambient,
    padBasis K T.E T.b R.b.ambient,T.left,T.right,
    paddedSignOf L T.D T.a S.b.ambient T.left T.leftSign,
    paddedSignOf K T.E T.b R.b.ambient T.right T.rightSign,
    T.size,T.d,T.u,T.transitionSign,T.stripSign,T.initial,T.final,G.m,G.even,G.u,G.regular,
    f,path,D,G.sz,G.embedding,G.left,G.right,G.strip,left,right⟩⟩

lemma castSweep {f g k l : C(M,P)} (h : Path f g) (a : k = f) (b : l = g) :
    sweep (h.cast a b) = sweep h := by
  subst k l
  rfl

/-- Match the two actual normal maps and extend their orientations across
the bicollar using the single relative cycle on the glued source. -/
theorem stackNormals : SeamSpec.stackNormals := by
  intro P M _ _ _ hm n z X Y a b c d e g h ha hb lo hi
  have : CompactSpace X.rep.M := X.rep.compact
  have : CompactSpace Y.rep.M := Y.rep.compact
  obtain ⟨U⟩ := adjust X.rep c
  obtain ⟨V'⟩ := adjust Y.rep d
  let R := sliceRep U 1
  let S := sliceRep V' 1
  have hf (x : M) : R.f (edge a x) = (e x,1) :=
    (U.fixed 1 (edge a x) (.inl (a.incl x).property)).trans (ha x)
  have hg (x : M) : S.f (edge b x) = (g x,0) :=
    (V'.fixed 1 (edge b x) (.inl (b.incl x).property)).trans (hb x)
  have low (x) (hx : x ∈ outer a) : (R.f x).2 = 0 :=
    (congrArg Prod.snd (U.fixed 1 x (.inl hx.1))).trans (lo x hx)
  have high (y) (hy : y ∈ outer b) : (S.f y).2 = 1 :=
    (congrArg Prod.snd (V'.fixed 1 y (.inl hy.1))).trans (hi y hy)
  have lp : ProductEnd a c R.f id := by
    refine ⟨1/4,by norm_num,?_⟩
    intro q hq t ht
    have p := U.product q t ht
    exact ⟨p.1.trans (congrArg Prod.fst (U.fixed 1 _ (.inl q.property))).symm,
      p.2.1 (lo q.val hq)⟩
  have rp : ProductEnd b d S.f (fun t => 1 - t) := by
    refine ⟨1/4,by norm_num,?_⟩
    intro q hq t ht
    have p := V'.product q t ht
    exact ⟨p.1.trans (congrArg Prod.fst (V'.fixed 1 _ (.inl q.property))).symm,
      p.2.2 (hi q.val hq)⟩
  obtain ⟨s,cs⟩ := buildStack hm a b c d
  have : CompactSpace s.W := s.compact
  obtain ⟨F,r,hL,hR,hI,localL,localR,deg⟩ := stackPairsOn P
    (adjustedPair (n := n+1) X U) (adjustedPair (n := n+1) Y V') M hm a b c d s e h hf hg low high
  obtain ⟨o,ol,orr,fund⟩ := SeamFundamental.extend (n := n)
    (X := cylinder P) (Y := cylinder P) X.rep Y.rep hm s r localL localR
  have oa : Agrees R s.i o (s.dim.trans X.rep.dim) :=
    fun x u v hv => (ol x u v hv).symm
  have ob : Agrees S s.j o (s.dim.trans X.rep.dim) :=
    fun x u v hv => (orr x u v hv).symm
  have xl : adjustedFace U a = e.toFun :=
    ContinuousMap.ext fun x => congrArg Prod.fst (hf x)
  have yr : adjustedFace V' b = g :=
    ContinuousMap.ext fun x => congrArg Prod.fst (hg x)
  let p := h.cast xl yr
  have seam : s.i.comp (onFace a) = s.j.comp (onFace b) :=
    ContinuousMap.ext fun x => (s.seam _ _).mpr ⟨x,rfl,rfl⟩
  obtain ⟨T⟩ := SeamFrames.transport stableComparison orientedTransition (W := s.W)
    (P := P) (X := M.carrier) R S (onFace a) (onFace b) s.i s.j s.left s.right
    (s.dim.trans X.rep.dim) seam ⟨e,xl⟩ o oa ob p
  have strip (t : I) (x : M) : F (s.j (s.strip (t,x))) = (sweep p (t,x),middle t) := by
    rw [show sweep p = sweep h from castSweep h xl yr]
    exact hI t x
  obtain ⟨⟨G,gl,gr⟩,fl,fr⟩ := SeamNormalGlue.realize R S a b c d s p F o
    cs hL hR strip lp rp oa ob T
  let Z : Result (s.dim.trans X.rep.dim) F o r z :=
    ⟨G.D.ξ,G.J,G.size,G.evenRank,fund _ _ G.J.regular,deg⟩
  have inMark (x : X.rep.M) (hx : x ∈ outer a) :
      F (s.i x) = ((X.rep.f x).1,0) := by
    have q : F (s.i x) = ((U.H (1,x)).1,portion (U.H (1,x)).2) := hL x
    rw [q,U.fixed 1 x (.inl hx.1),lo x hx]
    exact Prod.ext rfl (Subtype.ext (show (0:ℝ)/3 = 0 by ring))
  have outMark (y : Y.rep.M) (hy : y ∈ outer b) :
      F (s.j y) = ((Y.rep.f y).1,1) := by
    have q : F (s.j (s.shift y)) = ((V'.H (1,y)).1,last (V'.H (1,y)).2) := hR y
    rw [s.fixedOuter y hy,V'.fixed 1 y (.inl hy.1),hi y hy] at q
    exact q.trans (Prod.ext rfl (Subtype.ext (show ((2:ℝ)+1)/3 = 1 by ring)))
  exact ⟨U,V',s,F,r,o,Z,hL,hR,hI,inMark,outMark,fl,fr,localL,localR,oa,ob,p,fun _ => rfl,
    recordMatching U V' s p T G gl gr⟩

end IndexGeometry.TOP08.MatchSeam

namespace IndexGeometry.TOP08.MatchSeam
open JointTopology GEO12 TOP05 TOP05.CollarSpec NormalSpec NormalMapSpec BordismSpec
open SeamSpec PDSpec SmoothManifolds.CollarData
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500

lemma reducedPoint {P : Manifold} {K : PlaneBundle ℝ (P × I)} (D : Reduction K)
    {p q : P × I} (h : p = q) {v : K.Fiber p} {w : K.Fiber q} (e : K.point p v = K.point q w) :
    (⟨p.1,D.equiv p v⟩ : D.model.Total) = ⟨q.1,D.equiv q w⟩ := by
  subst q
  have he : v = w := Bundle.TotalSpace.mk_injective
    (F := (K.part (K.rank p)).F) (E := (K.part (K.rank p)).E) ⟨p,rfl⟩
    (sigma_mk_injective (i := K.rank p) (β := fun j => (K.part j).Total) e)
  rw [he]

/-- Identify fibers via the same reduced target point. -/
lemma compareFibers {P : Manifold} (D : JointTopology.VBundle ℝ P) {p q : P}
    (hp : p = q) {U V : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] (i : U ≃ₗ[ℝ] D.E p) (j : V ≃ₗ[ℝ] D.E q) :
    ∃ L : U ≃ₗ[ℝ] V, ∀ v, (⟨q,j (L v)⟩ : D.Total) = ⟨p,i v⟩ := by
  subst q
  exact ⟨i.trans j.symm,fun v => congrArg (fun w => (⟨p,w⟩ : D.Total))
    (j.apply_symm_apply (i v))⟩

theorem productComparison : SeamSpec.productComparison := by
  intro P n A R c U D Q x y N
  let l := fun w => (R.b.iso w).trans (D.equiv (R.f w))
  let k := fun w => (U.iso 1 w).trans (D.equiv (U.H (1,w)))
  choose L eq using fun p : Q =>
    compareFibers D.model (U.product p.val.1 p.val.2 p.property).1.symm (l (x p)) (k (y p))
  have read (p : Q) (v : N (x p)) :
      (⟨(U.H (1,y p)).1,normalValue U D (y p) (L p v)⟩ : D.model.Total) =
        ⟨(R.f (x p)).1,l (x p) v⟩ := eq p v
  refine ⟨L,?_,read,?_⟩
  · intro p h v
    have e : y p = x p := by
      dsimp only [x,y]
      rw [h]
      exact c.zero_section _
    have aux (x y : R.M) (h : y = x) (hx : x ∈ Boundary R.M)
        (w : N y) (v : N x)
        (h' : (⟨(U.H (1,y)).1,k y w⟩ : D.model.Total) = ⟨(R.f x).1,l x v⟩) :
        w.val = v.val := by
      subst y
      have a := reducedPoint D (U.fixed 1 x (.inl hx)) (U.agrees 1 x (.inr (.inl hx)) v)
      exact congrArg Subtype.val ((k x).injective (Bundle.TotalSpace.mk_injective _
        (h'.trans a.symm)))
    exact aux _ _ e p.val.1.property _ v (eq p v)
  · intro Z _ p v
    let i : C(Z,R.M) := ⟨fun z => x (p z),
      continuous_subtype_val.comp (continuous_subtype_val.comp p.continuous).fst⟩
    let j : C(Z,R.M) := ⟨fun z => y (p z),continuous_subtype_val.comp
      (c.toHomeomorph.continuous.comp (continuous_subtype_val.comp p.continuous))⟩
    let t : C(Z,I × R.M) := ⟨fun z => (1,j z),continuous_const.prodMk j.continuous⟩
    let w := fun z => L (p z) (v z)
    have pre := (SeamNormalGlue.idFamilies R.b rfl i v).trans
      (D.families (R.f.comp i) (fun z => R.b.iso (i z) (v z)))
    have post := (U.families t w).trans
      (D.families (U.H.comp t) (fun z => U.iso 1 (j z) (w z)))
    exact pre.trans ((congrArg Continuous (funext fun z => (eq (p z) (v z)).symm)).to_iff.trans
      post.symm)

lemma reparametrize {M N Y : Manifold} (b : Face N Y) (dim : Y.dim = M.dim + 1)
    (φ : M ≃ₘ⟮M.model,N.model⟯ N) :
    ∃ b' : Face M Y, (∀ x, edge b' x = edge b (φ x)) ∧ outer b' = outer b := by
  have md := φ.contMDiff.mdifferentiable (by simp)
  have inv := φ.symm.contMDiff.mdifferentiable (by simp)
  have inj (x : M) : Function.Injective (mfderiv M.model N.model φ x) := by
    have hj := mfderiv_comp x (inv (φ x)) (md x)
    rw [show (⇑φ.symm ∘ ⇑φ) = id from funext φ.symm_apply_apply,mfderiv_id] at hj
    intro u v h
    have eq := congrArg (mfderiv N.model M.model φ.symm (φ x)) h
    change ((mfderiv N.model M.model φ.symm (φ x)).comp (mfderiv M.model N.model φ x)) u =
      ((mfderiv N.model M.model φ.symm (φ x)).comp (mfderiv M.model N.model φ x)) v at eq
    rw [← hj] at eq
    exact eq
  have emb : Embedding M Y (edge b ∘ φ) := by
    refine ⟨⟨b.embed.1.1.comp φ.contMDiff,?_⟩,b.embed.2.comp φ.toHomeomorph.isEmbedding⟩
    intro x
    rw [mfderiv_comp x ((show Smooth N Y (edge b) from b.embed.1.1).mdifferentiable
      (by simp) _) (md x)]
    exact (b.embed.1.2 (φ x)).comp (inj x)
  have cl : IsClopen (Set.range (b.incl ∘ φ)) :=
    (φ.surjective.range_comp b.incl).symm ▸ b.clopen
  let b' : Face M Y := ⟨b.incl ∘ φ,emb,cl,dim⟩
  refine ⟨b',fun _ => rfl,?_⟩
  change Boundary Y \ Set.range (edge b ∘ φ) = _
  exact congrArg (fun T : Set Y => Boundary Y \ T) (φ.surjective.range_comp (edge b))

theorem stackIdentified : SeamSpec.stackIdentified := by
  intro P M N _ _ _ hm n z X Y a b c d φ e H h0 ha hb lo hi
  have dim : Y.rep.M.dim = M.dim + 1 :=
    (Y.rep.dim.trans X.rep.dim.symm).trans a.dim
  obtain ⟨b',eb,ob⟩ := reparametrize b dim φ
  let h : Path e.toFun (H.curry 1) := ⟨H.curry,ContinuousMap.ext h0,rfl⟩
  refine ⟨b',h,eb,ob,fun _ _ => rfl,stackNormals hm X Y a b' c d e h ha ?_ lo ?_⟩
  · intro x
    rw [eb]
    exact hb x
  · rw [ob]
    exact hi
end IndexGeometry.TOP08.MatchSeam
