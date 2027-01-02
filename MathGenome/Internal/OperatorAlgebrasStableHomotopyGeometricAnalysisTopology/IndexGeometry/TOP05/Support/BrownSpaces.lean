import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BrownSpaces
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BrownExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ConnectedLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs JointTopology JointTopology.Homotopy
open P202.Cellular P202Specs.Topology Function
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.Brown
open BrownSpec Cohomology CofiberSpec
open private moveBij from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws
set_option maxHeartbeats 1200000

variable {K L X A : CW.{u}}

lemma sphereTest {Y Z : BasedSpace.{u}} (p : BasedMap Y Z) (n : ℕ)
    (h : Bijective (ConnectedLiftSpec.post p (S n).val)) :
    Bijective (higherInduced n (⟨p.hom,p.point_eq⟩ : PointedMap Y Z Y.point Z.point)) := by
  obtain ⟨q,_,_,_,test⟩ := sphereComparison.{u} n
  let T := Spaces.sphere (n+1)
  let down (W : BasedSpace.{u}) (f : BasedMap (S n).val W) :
      PointedMap T W T.point W.point :=
    ⟨f.hom.comp ⟨ULift.up,continuous_uliftUp⟩,f.point_eq⟩
  have compare (W : BasedSpace.{u}) :
      ∃ e : Spaces.Classes (S n).val W ≃ HigherPi (n+1) W W.point,
      ∀ f : BasedMap (S n).val W, ∃ a : CubeMap (n+1) W.point,
        a.val = (down W f).map.comp q ∧ e (cls f) = cubeClass a := by
    obtain ⟨F,rep,sur,ker⟩ := test W
    have eq (f g : BasedMap (S n).val W) : F (down W f) = F (down W g) ↔ cls f = cls g := by
      rw [ker]
      constructor
      · rintro ⟨H⟩
        apply Quotient.sound
        refine ⟨⟨H.toHomotopy.compContinuousMap ⟨ULift.down,continuous_uliftDown⟩,?_⟩⟩
        rintro t _ (rfl : _ = (S n).val.point)
        exact H.eq_fst t (Set.mem_singleton T.point)
      · intro he
        obtain ⟨H⟩ := Cofiber.hom he
        refine ⟨⟨H.toHomotopy.compContinuousMap ⟨ULift.up,continuous_uliftUp⟩,?_⟩⟩
        rintro t _ (rfl : _ = T.point)
        exact H.eq_fst t (Set.mem_singleton (S n).val.point)
    let k : Spaces.Classes (S n).val W → Spaces.pi (n+1) W :=
      Quotient.lift (fun f => F (down W f)) (fun f g h => (eq f g).mpr (Quotient.sound h))
    have hk : Bijective k := by
      constructor
      · intro x y
        exact Quotient.inductionOn₂ x y fun f g => (eq f g).mp
      · intro x
        obtain ⟨f,rfl⟩ := sur x
        exact ⟨cls (⟨f.map.comp ⟨ULift.down,continuous_uliftDown⟩,f.point⟩ :
          BasedMap (S n).val W),rfl⟩
    refine ⟨(Equiv.ofBijective k hk).trans MulOpposite.opEquiv,fun f => ?_⟩
    obtain ⟨a,ha,he⟩ := rep (down W f)
    exact ⟨a,ha,congrArg MulOpposite.op he⟩
  obtain ⟨e,he⟩ := compare Y
  obtain ⟨d,hd⟩ := compare Z
  let r : PointedMap Y Z Y.point Z.point := ⟨p.hom,p.point_eq⟩
  apply (e.bijective.of_comp_iff _).mp
  have sq : higherInduced n r ∘ e = d ∘ ConnectedLiftSpec.post p (S n).val := by
    funext x
    induction x using Quotient.ind with
    | _ f =>
      obtain ⟨a,ha,ea⟩ := he f
      obtain ⟨b,hb,eb⟩ := hd (p.comp f)
      change higherInduced n r (e (cls f)) = d (cls (p.comp f))
      rw [ea,eb]
      have hab : cubeMap r a = b := Subtype.ext (by
        change r.map.comp a.val = b.val
        rw [ha,hb]
        rfl)
      exact congrArg cubeClass hab
  rw [sq]
  exact d.bijective.comp h

lemma compareUniversal (E : Theory.{u}) (j : ℤ) (a : E.H j K) (b : E.H j L)
    (hk : PathConnectedSpace K.val) (hl : PathConnectedSpace L.val)
    (ha : universal E j K a) (hb : universal E j L b)
    (p : BasedMap K.val L.val) (hp : E.pull j p b = a) :
    HPi.Spec.weakEquivalence p.hom := by
  constructor
  · let := pathConnectedSpace_iff_zerothHomotopy.mp hk
    let := pathConnectedSpace_iff_zerothHomotopy.mp hl
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ =>
      ⟨ZerothHomotopy.mk K.val.point,Subsingleton.elim _ _⟩⟩
  intro n x
  obtain ⟨path⟩ := hk.joined K.val.point x
  apply moveBij p.hom n path
  have h : Bijective (ConnectedLiftSpec.post p (S n).val) := by
    obtain ⟨_,h₁⟩ := ha n
    obtain ⟨_,h₂⟩ := hb n
    apply (show Bijective (evaluate E j (S n) L b) from h₂).of_comp_iff' _ |>.mp
    have eq : evaluate E j (S n) L b ∘ ConnectedLiftSpec.post p (S n).val =
        evaluate E j (S n) K a := by
      funext z
      induction z using Quotient.ind with
      | _ f =>
        change E.pull j (p.comp f) b = E.pull j f a
        rw [E.composition,AddMonoidHom.comp_apply,hp]
    rw [eq]
    exact h₁
  have aux {U V : Type u} [TopologicalSpace U] [TopologicalSpace V] {x : U} {y : V}
      (f : PointedMap U V x y) (hf : Bijective (higherInduced n f)) :
      Bijective (higherInduced n (⟨f.map,rfl⟩ : PointedMap U V x (f.map x))) := by
    rcases f with ⟨f,rfl⟩
    exact hf
  exact aux _ (sphereTest p n h)

lemma retractClass (E : Theory.{u}) (j : ℤ) (a : E.H j K)
    (hk : PathConnectedSpace K.val) (ha : universal E j K a)
    (hx : PathConnectedSpace X.val) (x : E.H j X) (i : BasedMap K.val X.val)
    (hi : E.pull j i x = a) :
    ∃ r : BasedMap X.val K.val, cls (r.comp i) = cls (.id K.val) ∧ E.pull j r a = x := by
  obtain ⟨Y,t,b,hy,_,ht,hb⟩ := enlargement E j X hx x
  let p := t.comp i
  have hp : E.pull j p b = a := by
    rw [show p = t.comp i from rfl,E.composition,AddMonoidHom.comp_apply,ht,hi]
  obtain ⟨s,hs,hs'⟩ := Cellular.basedWhitehead _ _ K.property.2.some Y.property.2.some
    p (compareUniversal E j a b hk hy ha hb p hp)
  refine ⟨s.comp t,Quotient.sound hs,?_⟩
  have eq := E.homotopy j (X := Y) (Y := Y) (p.comp s) (.id Y.val) hs'
  rw [E.composition,E.identity] at eq
  have h : E.pull j s a = b := by
    rw [← hp,← AddMonoidHom.comp_apply,eq]
    rfl
  rw [E.composition,AddMonoidHom.comp_apply,h,ht]

theorem extension : BrownSpec.extension.{u} := by
  intro E j K a hk ha A X i hi hx f x hf
  let W : ULift.{u} Bool → CW.{u} := fun z => if z.down then K else X
  have conn : ∀ z, PathConnectedSpace (W z).val := by
    rintro ⟨_|_⟩
    · exact hx
    · exact hk
  let v : ∀ z, E.H j (W z) := by
    rintro ⟨_|_⟩
    · exact x
    · exact a
  obtain ⟨b,hb⟩ := prescribe E j W v
  let l : BasedMap X.val (wedgeObj W).val := summand W ⟨false⟩
  let r : BasedMap K.val (wedgeObj W).val := summand W ⟨true⟩
  have hl : E.pull j l b = x := hb ⟨false⟩
  have hr : E.pull j r b = a := hb ⟨true⟩
  obtain ⟨P,k,_,hp,_,⟨d⟩⟩ := attachCylinder A (wedgeObj W) (wedgeObj W).property.2.some
    (connectedWedge W conn) (l.comp i) (r.comp f)
  obtain ⟨y,hy⟩ := d.extend E j b (by
    rw [E.composition,E.composition,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,hl,hr,hf])
  obtain ⟨s,hs,hs'⟩ := retractClass E j a hk ha hp y (k.comp r) (by
    rw [E.composition,AddMonoidHom.comp_apply,hy,hr])
  let g := s.comp (k.comp l)
  have hg : cls (g.comp i) = cls f :=
    (post s d.equalizes).trans (congrArg (pull f K.val) hs)
  obtain ⟨g',h₁,h₂⟩ := straighten i hi g f hg
  refine ⟨g',h₁,?_⟩
  rw [E.homotopy j _ _ (Cofiber.hom h₂)]
  unfold g
  rw [E.composition,AddMonoidHom.comp_apply,hs',E.composition,AddMonoidHom.comp_apply,hy,hl]

lemma vertex (X : CW.{u}) :
    ∃ (A : CW.{u}) (i : BasedMap A.val X.val),
      subcomplex (Z := A) (K := X) i ∧ Subsingleton A.val := by
  let c := X.property.2.some
  let := c.val
  obtain ⟨B,hB⟩ := vertexSubcomplex ({X.val.point} : Set X.val) (by
    rintro _ (rfl : _ = X.val.point)
    exact c.property)
  let D : Spaces.pairs X.val c := ⟨B,hB.symm ▸ Set.mem_singleton _⟩
  obtain ⟨w,_⟩ := partCells X c D
  let := w.val
  let A : CW := ⟨part X c D,⟨C1_6.cwGenerated _,weakHausdorff_of_t2 (A := part X c D)⟩,⟨w⟩⟩
  refine ⟨A,inc X c D,⟨Topology.IsEmbedding.subtypeVal,c,D,Subtype.range_coe⟩,?_⟩
  have eq (z : A.val) : z.val = X.val.point :=
    show z.val ∈ ({X.val.point} : Set X.val) from hB ▸ (show z.val ∈ B.carrier from z.property)
  exact ⟨fun z w => Subtype.ext ((eq z).trans (eq w).symm)⟩

theorem connectedRepresentation : BrownSpec.connectedRepresentation.{u} := by
  intro E j K a hk ha X hx
  constructor
  · intro z w
    refine Quotient.inductionOn₂ z w fun f g h => ?_
    change E.pull j f a = E.pull j g a at h
    obtain ⟨M⟩ := intervalExists X
    have conn : PathConnectedSpace M.V.val := by
      have join (y : M.V.val) : Joined M.V.val.point y := by
        obtain ⟨x,e⟩ := M.touch y
        suffices Joined M.V.val.point (M.i x) from this.trans e.symm
        have aux (b) (t : X.val) : Joined M.V.val.point (M.i (face X b t)) := by
          have p := (hx.joined X.val.point t).map (M.i.comp (face X b)).hom.continuous
          rw [(M.i.comp (face X b)).point_eq] at p
          exact p
        rcases eitherFace X x with ⟨t,rfl⟩|⟨t,rfl⟩ <;> exact aux _ _
      exact ⟨⟨M.V.val.point⟩,fun x y => (join x).symm.trans (join y)⟩
    let b := E.pull j M.proj (E.pull j f a)
    have compat : E.pull j (fork f g) a = E.pull j M.i b := by
      apply (E.wedge j (fun _ : ULift.{u} Bool => X) (wedgeCW _)).1
      funext t
      change E.pull j (face X t.down) (E.pull j (fork f g) a) =
        E.pull j (face X t.down) (E.pull j M.i (E.pull j M.proj (E.pull j f a)))
      rw [← AddMonoidHom.comp_apply,← E.composition,← AddMonoidHom.comp_apply,
        ← E.composition,← AddMonoidHom.comp_apply,← E.composition]
      rcases t with ⟨_|_⟩
      · rw [M.left,E.identity]; rfl
      · rw [M.right,E.identity]; exact h.symm
    obtain ⟨p,hp,_⟩ := extension E j K a hk ha _ _ M.i M.sub conn (fork f g) b compat
    have eq := post p M.hom
    change cls ((p.comp M.i).comp (face X false)) = cls ((p.comp M.i).comp (face X true)) at eq
    rw [hp] at eq
    exact eq
  · intro x
    obtain ⟨A,i,hi,hA⟩ := vertex X
    obtain ⟨g,_,hg⟩ := extension E j K a hk ha A X i hi hx (.const _ _) x
      ((E.reduced j A hA).elim _ _)
    exact ⟨cls g,hg⟩

open private vertices start from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2

/-- Start the relative approximation with representatives of all components,
choosing the given point itself on its component. -/
lemma basedApproximation (Y : BasedSpace.{u}) (hy : IsCGWH Y) :
    ∃ (L : CW.{u}) (p : BasedMap L.val Y), HPi.Spec.weakEquivalence p.hom := by
  classical
  let : HCG.Spec.Generated Y := hy.1
  let T := ZerothHomotopy Y
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  obtain ⟨c,sk⟩ := vertices T
  let a : T := ZerothHomotopy.mk Y.point
  choose r hr using (ZerothHomotopy.mk_surjective (X := Y))
  let f : C(T,Y) := ⟨fun t => if t = a then Y.point else r t,continuous_of_discreteTopology⟩
  have h : (fun t => ZerothHomotopy.mk (f t)) = id := by
    funext t
    change ZerothHomotopy.mk (if t = a then Y.point else r t) = t
    split
    · exact ‹t = a›.symm
    · exact hr t
  have bij : Bijective (fun t => ZerothHomotopy.mk (f t)) := h.symm ▸ bijective_id
  obtain ⟨Z,t,d,i,g,⟨_,B,_,e,he⟩,_,ext,hw⟩ :=
    C2_2.relative T Y f 1 le_rfl (start f bij 1 (.inl rfl))
  have ha : a ∈ skeleton T 0 := sk.ge (Set.mem_univ a)
  obtain ⟨m,hm,ha⟩ := Set.mem_iUnion₂.mp ha
  obtain rfl : m = 0 := by omega
  obtain ⟨b,z,hz⟩ := Set.mem_iUnion.mp ha
  have w : Spaces.basedCells (based Z (i a)) :=
    ⟨d,(e 0 b).val,z,(DFunLike.congr_fun (he 0 b) (interiorInclusion 0 z)).trans
      (congrArg i hz)⟩
  let := d.hausdorff
  let L : CW := ⟨based Z (i a),⟨C1_6.cwGenerated Z,weakHausdorff_of_t2 (A := Z)⟩,⟨w⟩⟩
  exact ⟨L,⟨g,(DFunLike.congr_fun ext a).trans (ite_eq_left rfl)⟩,hw⟩

lemma connectedSuspension (X : CW.{u}) : PathConnectedSpace (suspension X.val) := by
  have join (y : suspension X.val) : Joined (suspension X.val).point y := by
    apply Cofiber.susInd X.val _ y
    intro t x
    exact ⟨⟨⟨fun s => suspMk X.val (s*t) x,(continuous_suspMk X.val).comp
      ((continuous_id.mul continuous_const).prodMk continuous_const)⟩,
      by simp only [zero_mul]; exact Cofiber.susZero _ _,by simp only [one_mul]⟩⟩
  exact ⟨⟨(suspension X.val).point⟩,fun x y => (join x).symm.trans (join y)⟩

abbrev Ω (K : CW.{u}) := Spaces.mappingSpace SpaceBridge.circle K.val

lemma adjoints (K : CW.{u}) :
    ∃ (q : C(I,SpaceBridge.circle.{u})), Surjective q ∧
      ∀ X : CW.{u}, ∃ (e : BasedMap (suspension X.val) K.val ≃ BasedMap X.val (Ω K))
        (d : Spaces.Classes (suspension X.val) K.val ≃ Spaces.Classes X.val (Ω K)),
        (∀ f, d (cls f) = cls (e f)) ∧
        ∀ f x t, (show BasedMap SpaceBridge.circle K.val from e f x) (q t) =
          f (suspMk X.val t x) := by
  obtain ⟨q,hq,_,_,comp⟩ := suspensionComparison.{u}
  refine ⟨q,hq.surjective,fun X => ?_⟩
  obtain ⟨w,hp,hw⟩ := comp X.val X.property.1
  obtain ⟨_,_,e,he,d,hd⟩ := suspensionAdjunction X.val K.val X.property.1 K.property.1
  let l : BasedMap (suspension X.val) (smash SpaceBridge.circle X.val) :=
    ⟨⟨w,w.continuous⟩,hp⟩
  let r : BasedMap (smash SpaceBridge.circle X.val) (suspension X.val) :=
    ⟨⟨w.symm,w.symm.continuous⟩,w.symm_apply_eq.mpr hp.symm⟩
  have lr (f : BasedMap (suspension X.val) K.val) : (f.comp r).comp l = f :=
    BasedMap.ext fun x => congrArg f.hom (w.symm_apply_apply x)
  have rl (f : BasedMap (smash SpaceBridge.circle X.val) K.val) : (f.comp l).comp r = f :=
    BasedMap.ext fun x => congrArg f.hom (w.apply_symm_apply x)
  let u₁ : BasedMap (suspension X.val) K.val ≃ BasedMap (smash SpaceBridge.circle X.val) K.val :=
    ⟨fun f => f.comp r,fun f => f.comp l,lr,rl⟩
  let u₂ : Spaces.Classes (suspension X.val) K.val ≃
      Spaces.Classes (smash SpaceBridge.circle X.val) K.val :=
    ⟨pull r K.val,pull l K.val,fun x => Quotient.inductionOn x fun f => congrArg cls (lr f),
      fun x => Quotient.inductionOn x fun f => congrArg cls (rl f)⟩
  refine ⟨u₁.trans e,u₂.trans d,fun f => hd (f.comp r),fun f x t => ?_⟩
  exact (he (f.comp r) x (q t)).trans (congrArg f.hom (w.symm_apply_eq.mpr (hw t x).symm))

theorem loopRepresentation : BrownSpec.loopRepresentation.{u} := by
  intro E j K a hk ha
  have ho : IsCGWH (Ω K) :=
    (suspensionAdjunction K.val K.val K.property.1 K.property.1).2.1
  obtain ⟨L,p,hp⟩ := basedApproximation (Ω K) ho
  obtain ⟨q,hq,adj⟩ := adjoints K
  obtain ⟨e,_,_,he⟩ := adj L
  obtain ⟨v,rfl⟩ := e.surjective p
  let b := (E.shift j L (suspensionCW L)).symm
    (E.pull (j+1) (X := Susp L (suspensionCW L)) v a)
  refine ⟨L,e v,b,hp,fun X => ?_⟩
  obtain ⟨u,d,hd,hu⟩ := adj X
  have nat (f : BasedMap X.val L.val) : u (v.comp (suspMap f)) = (e v).comp f := by
    apply BasedMap.ext
    intro x
    apply BasedMap.ext
    intro y
    obtain ⟨t,rfl⟩ := hq y
    exact (hu _ x t).trans (he v (f x) t).symm
  have hc := (ConnectedLift.classes (e v) L.property.1 ho X.val X.property.2.some).2 hp
  let SX := Susp X (suspensionCW X)
  have hconn := connectedRepresentation E (j+1) K a hk ha SX (connectedSuspension X)
  have comm : (E.shift j X (suspensionCW X)) ∘ evaluate E j X L b =
      evaluate E (j+1) SX K a ∘ d.symm ∘ ConnectedLiftSpec.post (e v) X.val := by
    funext z
    induction z using Quotient.ind with
    | _ f =>
      change E.shift j X (suspensionCW X) (E.pull j f b) =
        evaluate E (j+1) SX K a (d.symm (cls ((e v).comp f)))
      rw [← nat f,← hd,d.symm_apply_apply,E.natural j f _ (suspensionCW L)]
      unfold b
      rw [AddEquiv.apply_symm_apply]
      exact (DFunLike.congr_fun (E.composition (j+1) (X := SX)
        (Y := Susp L (suspensionCW L)) (Z := K) (suspMap f) v) a).symm
  apply ((E.shift j X (suspensionCW X)).bijective.of_comp_iff' _).mp
  rw [comm]
  exact hconn.comp (d.symm.bijective.comp hc)

theorem representation : BrownSpec.representation.{u} := by
  intro E j
  obtain ⟨K,_,a,hk,_,_,ha⟩ := enlargement E (j+1) (S 0) (connectedS 0) 0
  obtain ⟨L,_,b,_,hb⟩ := loopRepresentation E j K a hk ha
  exact ⟨L,b,hb⟩

end IndexGeometry.TOP05.Brown
