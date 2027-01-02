import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IncidenceSuspension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IncidenceGenerators
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IncidenceBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_9
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Algebra.DirectSum.Finsupp
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCubeSphere
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Incidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWQuotient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_2

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular AdvancedHomologicalAlgebra
universe u
namespace IndexGeometry.TOP05.Incidence
open Cohomology Couples IncidenceSpec

lemma exactPairOfElements {X Y Z : Ab.{u}} {f : X →+ Y} {g : Y →+ Z}
    (h : ExactAt f g) : ExactPair (AddCommGrpCat.ofHom f) (AddCommGrpCat.ofHom g) := by
  refine ⟨?_, ?_⟩
  · ext x
    exact (h (f x)).mpr ⟨x,rfl⟩
  · exact (ShortComplex.ab_exact_iff_function_exact _).mpr h

structure IsExact (R : Diagram.{u}) : Prop where
  ij : ∀ p n, ExactAt (R.i p n) (R.j p n)
  jk : ∀ p n, ExactAt (R.j p n) (R.k p n)
  ki : ∀ p n, ExactAt (R.k p n) (R.i p (n+1))

def realize (R : Diagram.{u}) (h : IsExact R) : Realization R where
  C := {
    D := R.D
    E := R.E
    i := fun p q n e => by subst q; exact AddCommGrpCat.ofHom (R.i p n)
    j := fun p q n e => by
                            have eq : q = p := by omega
                            clear e; subst q; exact AddCommGrpCat.ofHom (R.j p n)
    k := fun p q n m e l => by subst q m; exact AddCommGrpCat.ofHom (R.k p n)
    exact_ij := by
      intro p q a n e l
      have eq : a = p := by omega
      subst eq
      subst q
      exact exactPairOfElements (h.ij a n)
    exact_jk := by
      intro p a b n m e l w
      have eq : a = p := by omega
      subst eq
      subst b m
      exact exactPairOfElements (h.jk a n)
    exact_ki := by
      intro p q n m e l
      subst q m
      exact exactPairOfElements (h.ki p n) }
  a _ _ := AddEquiv.refl _
  b _ _ := AddEquiv.refl _
  ci _ _ _ := rfl
  cj _ _ _ := rfl
  ck _ _ _ := rfl

variable {B F : FinCW.{u}} (G : Geometry B)

theorem coExact (T : Theory.{u}) : IsExact (coDiagram G T) where
  ij p n := (T.cofiber n (G.co p).f (G.co p).cone (G.co p).sus).1
  jk p n := (T.cofiber n (G.co p).f (G.co p).cone (G.co p).sus).2.1
  ki p n := (T.cofiber n (G.co p).f (G.co p).cone (G.co p).sus).2.2

lemma lowerExact (U : Homology.Theory.{u}) {A X Y : CW.{u}} (t : Triangle A X Y)
    (n m : ℤ) (h : n = m+1) :
    ExactAt (U.push n (X := X) (Y := Y) t.g) (lower U t n m h) ∧
    ExactAt (lower U t n m h) (U.push m (X := A) (Y := X) t.f) := by
  subst n
  exact (U.cofiber m t.f t.cone t.sus).2

theorem hoExact (U : Homology.Theory.{u}) : IsExact (hoDiagram G U) where
  ij p n := (U.cofiber (-n) (G.ho p).f (G.ho p).cone (G.ho p).sus).1
  jk p n := (lowerExact U (G.ho p) (-n) (-(n+1)) (by omega)).1
  ki p n := (lowerExact U (G.ho p) (-n) (-(n+1)) (by omega)).2

def coCouple (T : Theory.{u}) := realize _ (coExact G T)
def hoCouple (U : Homology.Theory.{u}) := realize _ (hoExact G U)

open scoped unitInterval
section
variable {A X Y A' X' Y' : CW.{u}} (t : Triangle A X Y) (v : Triangle A' X' Y')
  (a : BasedMap A.val A'.val) (b : BasedMap X.val X'.val) (c : BasedMap Y.val Y'.val)

abbrev connectingMap := (collapse t.f).comp t.cone.toCone

structure Square : Prop where
  first : ∀ x, b (t.f x) = v.f (a x)
  second : ∀ x, c (t.g x) = v.g (b x)

lemma preRel {D E H : BasedSpace.{u}} {g g' : BasedMap E H}
    (h : g.hom.HomotopicRel g'.hom {E.point}) (f : BasedMap D E) :
    (g.comp f).hom.HomotopicRel (g'.comp f).hom {D.point} := by
  obtain ⟨w⟩ := h
  refine ⟨{ toHomotopy := w.toHomotopy.compContinuousMap f.hom, prop' := ?_ }⟩
  rintro s _ (rfl : _ = D.point)
  exact w.prop' s (f D.point) f.point_eq

lemma connectingNatural (h : Square t v a b c) :
    ((connectingMap v).comp c).hom.HomotopicRel
      ((suspMap a).comp (connectingMap t)).hom {Y.val.point} := by
  let w : C(I × A.val, mappingCone v.f) :=
    ⟨fun z => coneCylinder v.f (z.1,a z.2), (coneCylinder v.f).continuous.comp
      (continuous_fst.prodMk (a.hom.continuous.comp continuous_snd))⟩
  let d := Cofiber.glue t.f ((coneInclusion v.f).comp b) w
    (fun x => (coneCylinder_zero v.f (a x)).trans
      (congrArg (coneInclusion v.f) (h.first x).symm))
    (fun x => coneCylinder_one v.f (a x))
    (fun s => by change coneCylinder v.f (s,a A.val.point) = _; rw [a.point_eq,coneCylinder_point])
  have e : c.comp t.cone.fromCone = v.cone.fromCone.comp d := by
    apply BasedMap.ext
    intro z
    refine Cofiber.coneInd t.f (P := fun x =>
      c (t.cone.fromCone x) = v.cone.fromCone (d x)) h.second ?_ z
    intro s x
    change c (t.cone.fromCone _) = v.cone.fromCone (coneCylinder v.f (s,a x))
    rw [t.kill, v.kill, c.point_eq]
  have l : (collapse v.f).comp d = (suspMap a).comp (collapse t.f) := by
    apply BasedMap.ext
    intro z
    refine Cofiber.coneInd t.f (P := fun x =>
      collapse v.f (d x) = suspMap a (collapse t.f x)) ?_ ?_ z
    · intro x; exact (suspMap a).point_eq.symm
    · intro s x; exact (suspMap_mk a s x).symm
  have r := t.cone.left.comp_continuousMap ((connectingMap v).comp c).hom
  apply r.symm.trans
  change ((connectingMap v).comp ((c.comp t.cone.fromCone).comp t.cone.toCone)).hom.HomotopicRel _ _
  rw [e]
  have z := preRel (g := v.cone.toCone.comp v.cone.fromCone)
    (g' := BasedMap.id _) v.cone.right (d.comp t.cone.toCone)
  have z' := z.comp_continuousMap (collapse v.f).hom
  change _root_.ContinuousMap.HomotopicRel _ (((collapse v.f).comp d).comp t.cone.toCone).hom _ at z'
  rw [l] at z'
  exact z'

abbrev pull (T : Theory.{u}) (n : ℤ) (A X : CW.{u}) (f : BasedMap A.val X.val) :=
  T.pull n (X := A) (Y := X) f

abbrev push (U : Homology.Theory.{u}) (n : ℤ) (A X : CW.{u}) (f : BasedMap A.val X.val) :=
  U.push n (X := A) (Y := X) f

lemma pullSq (T : Theory.{u}) (n : ℤ) (f : BasedMap A.val X.val)
    (g : BasedMap A'.val X'.val) (e : ∀ x, b (f x) = g (a x)) (x : T.H n X') :
    pull T n A A' a (pull T n A' X' g x) = pull T n A X f (pull T n X X' b x) := by
  have h := T.composition n (X := A) (Y := A') (Z := X') a g
  rw [show g.comp a = b.comp f from BasedMap.ext fun z => (e z).symm,
    T.composition n (X := A) (Y := X) (Z := X') f b] at h
  exact DFunLike.congr_fun h.symm x

lemma pushSq (U : Homology.Theory.{u}) (n : ℤ) (f : BasedMap A.val X.val)
    (g : BasedMap A'.val X'.val) (e : ∀ x, b (f x) = g (a x)) (x : U.H n A) :
    push U n X X' b (push U n A X f x) = push U n A' X' g (push U n A A' a x) := by
  have h := U.composition n (X := A) (Y := A') (Z := X') a g
  rw [show g.comp a = b.comp f from BasedMap.ext fun z => (e z).symm,
    U.composition n (X := A) (Y := X) (Z := X') f b] at h
  exact DFunLike.congr_fun h x

lemma pullBoundary (h : Square t v a b c) (T : Theory.{u}) (n : ℤ) (x : T.H n A') :
    pull T (n+1) Y Y' c (boundary T.toGradedFunctor n v.cone v.sus x) =
      boundary T.toGradedFunctor n t.cone t.sus (pull T n A A' a x) := by
  have e := T.homotopy (n+1) (X := Y) (Y := Susp A' v.sus) _ _
    (connectingNatural t v a b c h)
  rw [T.composition _ (X := Y) (Y := Y') (Z := Susp A' v.sus) c (connectingMap v),
      T.composition _ (X := Y) (Y := Susp A t.sus) (Z := Susp A' v.sus)
        (connectingMap t) (suspMap a)] at e
  change _ = pull T (n+1) Y (Susp A t.sus) (connectingMap t)
    (T.shift n A t.sus (T.pull n (X := A) (Y := A') a x))
  rw [T.natural]
  exact DFunLike.congr_fun e (T.shift n A' v.sus x)

lemma pushBoundary (h : Square t v a b c) (U : Homology.Theory.{u}) (n m : ℤ)
    (w : n = m+1) (x : U.H n Y) :
    push U m A A' a (lower U t n m w x) = lower U v n m w (push U n Y Y' c x) := by
  subst n
  have e := U.homotopy (m+1) (X := Y) (Y := Susp A' v.sus) _ _
    (connectingNatural t v a b c h)
  rw [U.composition _ (X := Y) (Y := Y') (Z := Susp A' v.sus) c (connectingMap v),
      U.composition _ (X := Y) (Y := Susp A t.sus) (Z := Susp A' v.sus)
        (connectingMap t) (suspMap a)] at e
  apply (U.shift m A' v.sus).injective
  change U.shift m A' v.sus (U.push m (X := A) (Y := A') a
    ((U.shift m A t.sus).symm (push U (m+1) Y (Susp A t.sus) (connectingMap t) x))) =
    U.shift m A' v.sus ((U.shift m A' v.sus).symm
      (push U (m+1) Y' (Susp A' v.sus) (connectingMap v) (push U (m+1) Y Y' c x)))
  rw [U.natural m (X := A) (Y := A') a t.sus v.sus, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]
  exact DFunLike.congr_fun e.symm x
end

section
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {V A : Set X} {W D : Set Y} (P : Piece V A) (Q : Piece W D)

lemma onPiece {Z : BasedSpace.{u}} (a b : BasedMap P.obj.val Z)
    (e : ∀ x, a (P.atPt x) = b (P.atPt x)) : ∀ z, a z = b z := by
  intro z
  obtain ⟨x,rfl⟩ := P.quot.surjective z
  rcases x with x|⟨⟩
  · exact e x
  · change a (P.q (Spaces.plus (TopCat.of ↥V)).point) = b (P.q (Spaces.plus (TopCat.of ↥V)).point)
    rw [P.q.point_eq,a.point_eq,b.point_eq]

lemma mapPiece (f : C(X,Y)) (h : Set.MapsTo f V W) (d : Set.MapsTo f A D) :
    ∃ g : BasedMap P.obj.val Q.obj.val, ∀ x : V,
      g (P.atPt x) = Q.atPt ⟨f x.val,h x.property⟩ := by
  let r : C(↥V,↥W) := ⟨fun x => ⟨f x.val,h x.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let k := Q.q.comp (TheoriesSpec.plusMap (A := TopCat.of ↥V) (X := TopCat.of ↥W) r)
  have z : ∀ x, P.q x = P.obj.val.point → k x = Q.obj.val.point := by
    rintro (x|⟨⟩) hx
    · exact (Q.base (r x)).mpr (d ((P.base x).mp hx))
    · exact k.point_eq
  have e : ∀ x y, P.q x = P.q y → k x = k y := by
    rintro (x|⟨⟩) (y|⟨⟩) he
    · rcases P.sep x y he with rfl|hx
      · rfl
      have hz := (P.base x).mpr hx
      exact (z _ hz).trans (z _ (he.symm.trans hz)).symm
    · exact (z _ (he.trans P.q.point_eq)).trans k.point_eq.symm
    · exact k.point_eq.trans (z _ (he.symm.trans P.q.point_eq)).symm
    · rfl
  choose s hs using P.quot.surjective
  let g := fun x => k (s x)
  have l : ∀ x, g (P.q x) = k x := fun x => e _ _ (hs _)
  have cg : Continuous g := P.quot.continuous_iff.mpr (k.hom.continuous.congr fun x => (l x).symm)
  exact ⟨⟨⟨g,cg⟩,z _ (hs _)⟩,fun x => l (.inl x)⟩
end

variable (K : Geometry F) (f : CellularMap B.X F.X)

theorem induced : Nonempty (Induced G K f) := by
  choose q hq using fun p => mapPiece (G.Q p) (K.Q p) f.map
    (fun _ _ => trivial) (f.skeletal _)
  choose s hs using fun p => mapPiece (G.S p) (K.S p) f.map
    (f.skeletal _) (by simp [Set.MapsTo])
  choose l hl using fun p => mapPiece (G.L p) (K.L p) f.map
    (f.skeletal _) (f.skeletal _)
  exact ⟨⟨q,s,l,hq,hs,hl⟩⟩

variable {G K f} (m : Induced G K f)

lemma coSquare (p : ℤ) : Square (G.co p) (K.co p) (m.l p) (m.q p) (m.q (p+1)) where
  first := by
    apply onPiece (G.L p) ((m.q p).comp (G.co p).f) ((K.co p).f.comp (m.l p))
    intro x
    change m.q p ((G.co p).f _) = (K.co p).f (m.l p _)
    rw [G.cf,m.eqQ,m.eqL,K.cf]
  second := by
    apply onPiece (G.Q p) ((m.q (p+1)).comp (G.co p).g) ((K.co p).g.comp (m.q p))
    intro x
    change m.q (p+1) ((G.co p).g _) = (K.co p).g (m.q p _)
    rw [G.cg,m.eqQ,m.eqQ,K.cg]

lemma hoSquare (p : ℤ) : Square (G.ho p) (K.ho p) (m.s (p+1)) (m.s p) (m.l (-p)) where
  first := by
    apply onPiece (G.S (p+1)) ((m.s p).comp (G.ho p).f) ((K.ho p).f.comp (m.s (p+1)))
    intro x
    change m.s p ((G.ho p).f _) = (K.ho p).f (m.s (p+1) _)
    obtain ⟨y,ey,hy⟩ := G.hf p x
    rw [hy,m.eqS,m.eqS]
    obtain ⟨z,ez,hz⟩ := K.hf p ⟨f.map x.val,f.skeletal _ x.property⟩
    rw [hz]
    exact congrArg (K.S p).atPt (Subtype.ext ((congrArg f.map ey).trans ez.symm))
  second := by
    apply onPiece (G.S p) ((m.l (-p)).comp (G.ho p).g) ((K.ho p).g.comp (m.s p))
    intro x
    change m.l (-p) ((G.ho p).g _) = (K.ho p).g (m.s p _)
    rw [G.hg,m.eqL,m.eqS,K.hg]

include m in
def coComparison (T : Theory.{u}) :
    Couples.Comparison (coCouple K T).C (coCouple G T).C where
  f p n := pull T n (G.Q p).obj (K.Q p).obj (m.q p)
  g p n := pull T n (G.L p).obj (K.L p).obj (m.l p)
  ci p n x := pullSq (A := (G.Q p).obj) (X := (G.Q (p+1)).obj)
    (A' := (K.Q p).obj) (X' := (K.Q (p+1)).obj)
    _ _ T n _ _ (coSquare m p).second x
  cj p n x := pullSq (A := (G.L p).obj) (X := (G.Q p).obj)
    (A' := (K.L p).obj) (X' := (K.Q p).obj)
    _ _ T n _ _ (coSquare m p).first x
  ck p n x := pullBoundary _ _ _ _ _ (coSquare m p) T n x

include m in
def hoComparison (U : Homology.Theory.{u}) :
    Couples.Comparison (hoCouple G U).C (hoCouple K U).C where
  f p n := push U (-n) (G.S p).obj (K.S p).obj (m.s p)
  g p n := push U (-n) (G.L (-p)).obj (K.L (-p)).obj (m.l (-p))
  ci p n x := pushSq (A := (G.S (p+1)).obj) (X := (G.S p).obj)
    (A' := (K.S (p+1)).obj) (X' := (K.S p).obj)
    _ _ U (-n) _ _ (hoSquare m p).first x
  cj p n x := pushSq (A := (G.S p).obj) (X := (G.L (-p)).obj)
    (A' := (K.S p).obj) (X' := (K.L (-p)).obj)
    _ _ U (-n) _ _ (hoSquare m p).second x
  ck p n x := pushBoundary _ _ _ _ _ (hoSquare m p) U (-n) (-(n+1)) (by omega) x


section
variable {A X Y : CW.{u}} (i : BasedMap A.val X.val) (q : BasedMap X.val Y.val)

/-- A quotient triangle from the single extension problem for the cone cylinder. -/
theorem quotientCone (hq : Topology.IsQuotientMap q)
    (ker : ∀ x y, q x = q y → x = y ∨ x ∈ Set.range i ∧ y ∈ Set.range i)
    (zero : ∀ a, q (i a) = Y.val.point)
    (H : C(I × X.val,mappingCone i))
    (start : ∀ x, H (0,x) = coneInclusion i x)
    (track : ∀ s a, H (s,i a) = coneCylinder i (s,a)) :
    ∃ D : ConeModel (A := A) (X := X) i Y,
      (∀ x, D.fromCone (coneInclusion i x) = q x) ∧
      ∀ z, D.fromCone (coneCylinder i z) = Y.val.point := by
  have base (s : I) : H (s,X.val.point) = (mappingCone i).point := by
    simpa only [i.point_eq,coneCylinder_point] using track s A.val.point
  let d := Cofiber.glue i q (ContinuousMap.const _ Y.val.point)
    (fun a => (zero a).symm) (fun _ => rfl) (fun _ => rfl)
  choose r hr using hq.surjective
  have same (x y) (e : q x = q y) : H (1,x) = H (1,y) := by
    rcases ker x y e with rfl|⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    · rfl
    rw [track,track,coneCylinder_one,coneCylinder_one]
  let back := fun y => H (1,r y)
  have lift (x) : back (q x) = H (1,x) := same _ _ (hr _)
  have cb : Continuous back := hq.continuous_iff.mpr
    ((H.continuous.comp (continuous_const.prodMk continuous_id)).congr fun x => (lift x).symm)
  let b : BasedMap Y.val (mappingCone i) :=
    ⟨⟨back,cb⟩,(same _ X.val.point ((hr _).trans q.point_eq.symm)).trans (base 1)⟩
  refine ⟨⟨b,d,?_,?_⟩,fun _ => rfl,fun _ => rfl⟩
  · let L := fun z : I × Y.val => d (H (z.1,r z.2))
    have l (s x) : L (s,q x) = d (H (s,x)) := by
      unfold L
      dsimp only
      generalize hy : r (q x) = y
      rcases ker y x (hy ▸ hr (q x)) with rfl|⟨⟨a,rfl⟩,⟨a',rfl⟩⟩
      · rfl
      rw [track,track]
      rfl
    have cl : Continuous L := hq.continuous_lift_prod_right
      ((d.hom.continuous.comp H.continuous).congr fun z => (l z.1 z.2).symm)
    apply ContinuousMap.HomotopicRel.symm
    apply Cofiber.hom (a := .id _) (b := d.comp b)
    apply Cofiber.rel ⟨L,cl⟩
    · intro y
      change d (H (0,r y)) = y
      rw [start]
      exact hr y
    · intro y; rfl
    · intro s
      change L (s,Y.val.point) = _
      exact (congrArg (fun y => L (s,y)) q.point_eq.symm).trans ((l s _).trans ((congrArg d (base s)).trans d.point_eq))
  · let V : C(I × I × A.val,mappingCone i) :=
      ⟨fun z => coneCylinder i (max z.1 z.2.1,z.2.2),
        (coneCylinder i).continuous.comp
          ((continuous_fst.max continuous_snd.fst).prodMk continuous_snd.snd)⟩
    let L := Cofiber.family i H V (fun s a => by
      change coneCylinder i (max s 0,a) = H (s,i a)
      rw [max_eq_left (show 0 ≤ s from s.property.1),track]) (fun s a => by
      change coneCylinder i (max s 1,a) = H (s,X.val.point)
      rw [max_eq_right (show s ≤ 1 from s.property.2),coneCylinder_one,base])
      (fun s t => (coneCylinder_point i _).trans (base s).symm)
    apply ContinuousMap.HomotopicRel.symm
    apply Cofiber.hom (a := .id _) (b := b.comp d)
    apply Cofiber.rel L _ _ base
    · refine Cofiber.coneInd i start ?_
      intro s a
      change coneCylinder i (max 0 s,a) = coneCylinder i (s,a)
      rw [max_eq_right (show 0 ≤ s from s.property.1)]
    · refine Cofiber.coneInd i (fun x => (lift x).symm) ?_
      intro s a
      change coneCylinder i (max 1 s,a) = b Y.val.point
      rw [max_eq_left (show s ≤ 1 from s.property.2),coneCylinder_one,b.point_eq]
end

section
variable {X : Type u} [TopologicalSpace X] {U V W : Set X}
  (P : Piece U W) (Q : Piece V W) (R : Piece V U) (h : U ⊆ V)

lemma casesPiece (x : P.obj.val) : x = P.obj.val.point ∨ ∃ y, x = P.atPt y := by
  obtain ⟨y,rfl⟩ := P.quot.surjective x
  rcases y with y|⟨⟩
  · exact .inr ⟨y,rfl⟩
  · exact .inl P.q.point_eq

lemma inclPiece (h : U ⊆ V) :
    ∃ i : BasedMap P.obj.val Q.obj.val, ∀ a, i (P.atPt a) = Q.atPt ⟨a.val,h a.property⟩ :=
  mapPiece P Q (ContinuousMap.id X) h (fun _ hx => hx)

lemma quotientPiece (hw : W ⊆ U) :
    ∃ q : BasedMap Q.obj.val R.obj.val, ∀ x, q (Q.atPt x) = R.atPt x :=
  mapPiece Q R (ContinuousMap.id X) (fun _ hx => hx) hw

variable (i : BasedMap P.obj.val Q.obj.val) (q : BasedMap Q.obj.val R.obj.val)

include h in
lemma quotientProperties (hi : ∀ a, i (P.atPt a) = Q.atPt ⟨a.val,h a.property⟩)
    (hq : ∀ x, q (Q.atPt x) = R.atPt x) :
    Topology.IsQuotientMap q ∧
    (∀ x y, q x = q y → x = y ∨ x ∈ Set.range i ∧ y ∈ Set.range i) ∧
    ∀ a, q (i a) = R.obj.val.point := by
  have eq : q ∘ Q.q = R.q := by
    funext x
    rcases x with x|⟨⟩
    · exact hq x
    · exact (congrArg q Q.q.point_eq).trans (q.point_eq.trans R.q.point_eq.symm)
  have ker (x) (e : q x = R.obj.val.point) : x ∈ Set.range i := by
    rcases casesPiece Q x with rfl|⟨y,rfl⟩
    · exact ⟨_,i.point_eq⟩
    rw [hq] at e
    exact ⟨_,hi ⟨y.val,(R.base y).mp e⟩⟩
  refine ⟨Q.quot.of_comp_iff.mp (eq.symm ▸ R.quot),?_,?_⟩
  · intro x y e
    by_cases hx : q x = R.obj.val.point
    · exact .inr ⟨ker x hx,ker y (e.symm.trans hx)⟩
    left
    rcases casesPiece Q x with rfl|⟨a,rfl⟩
    · exact (hx q.point_eq).elim
    rcases casesPiece Q y with rfl|⟨b,rfl⟩
    · exact (hx (e.trans q.point_eq)).elim
    rw [hq,hq] at e
    rcases R.sep a b e with rfl|w
    · rfl
    exact (hx ((hq a).trans ((R.base a).mpr w))).elim
  · intro a
    rcases casesPiece P a with rfl|⟨x,rfl⟩
    · rw [i.point_eq,q.point_eq]
    rw [hi,hq]
    exact (R.base _).mpr x.property

/-- Extension property for the inclusion of the lower skeleton. -/
def ExtendsAlong (U V : Set X) (h : U ⊆ V) : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z] (f : C(↥V,Z)) (H : C(I × ↥U,Z)),
    (∀ x, H (0,x) = f ⟨x.val,h x.property⟩) →
    ∃ L : C(I × ↥V,Z), (∀ y, L (0,y) = f y) ∧
      ∀ s x, L (s,⟨x.val,h x.property⟩) = H (s,x)

abbrev rep {A : Set X} (D : Piece V A) : C(↥V,D.obj.val) :=
  D.q.hom.comp ⟨Sum.inl,continuous_inl⟩

lemma descendFamily {Z : BasedSpace.{u}} (H : C(I × ↥V,Z))
    (hz : ∀ s (y : V), y.val ∈ W → H (s,y) = Z.point) :
    ∃ L : C(I × Q.obj.val,Z), (∀ s y, L (s,Q.atPt y) = H (s,y)) ∧
      ∀ s, L (s,Q.obj.val.point) = Z.point := by
  let F : C(↥V,C(I,Z)) := ContinuousMap.curry ⟨fun z => H z.swap,H.continuous.comp continuous_swap⟩
  let z := ContinuousMap.const I Z.point
  let k : C(↥V ⊕ (PUnit : Type u),C(I,Z)) :=
    ⟨Sum.elim F (fun _ => z),F.continuous.sumElim continuous_const⟩
  have b (x) (e : Q.q x = Q.obj.val.point) : k x = z := by
    rcases x with x|⟨⟩
    · exact ContinuousMap.ext fun s => hz s x ((Q.base x).mp e)
    · rfl
  have e (x y) (w : Q.q x = Q.q y) : k x = k y := by
    rcases x with x|⟨⟩ <;> rcases y with y|⟨⟩
    · rcases Q.sep x y w with rfl|a
      · rfl
      exact (b _ ((Q.base x).mpr a)).trans (b _ (w.symm.trans ((Q.base x).mpr a))).symm
    · exact b _ (w.trans Q.q.point_eq)
    · exact (b _ (w.symm.trans Q.q.point_eq)).symm
    · rfl
  choose r hr using Q.quot.surjective
  let g := fun x => k (r x)
  have l (x) : g (Q.q x) = k x := e _ _ (hr _)
  have cg : Continuous g := Q.quot.continuous_iff.mpr (k.continuous.congr fun x => (l x).symm)
  exact ⟨⟨fun p => g p.2 p.1,(cg.comp continuous_snd).eval continuous_fst⟩,
    fun s y => DFunLike.congr_fun (l (.inl y)) s,
    fun s => DFunLike.congr_fun (b _ (hr _)) s⟩

lemma pieceTriangle (hw : W ⊆ U) (hep : ExtendsAlong U V h)
    (sus : IsObject (suspension P.obj.val)) :
    ∃ t : Triangle P.obj Q.obj R.obj,
      (∀ a, t.f (P.atPt a) = Q.atPt ⟨a.val,h a.property⟩) ∧
      ∀ x, t.g (Q.atPt x) = R.atPt x := by
  obtain ⟨a,ha⟩ := inclPiece P Q h
  obtain ⟨b,hb⟩ := quotientPiece Q R hw
  obtain ⟨quot,ker,zero⟩ := quotientProperties P Q R h a b ha hb
  let g := (coneInclusion a).hom.comp (rep Q)
  let H : C(I × ↥U,mappingCone a) := ⟨fun z => coneCylinder a (z.1,P.atPt z.2),
    (coneCylinder a).continuous.comp (continuous_fst.prodMk ((rep P).continuous.comp continuous_snd))⟩
  obtain ⟨F,h₀,hF⟩ := hep (mappingCone a) g H (fun x =>
    (coneCylinder_zero a (P.atPt x)).trans (congrArg (coneInclusion a) (ha x)))
  have z (s : I) (y : V) (e : y.val ∈ W) : F (s,y) = (mappingCone a).point := by
    let x : U := ⟨y.val,hw e⟩
    refine (hF s x).trans ?_
    change coneCylinder a (s,P.q (.inl x)) = _
    rw [(P.base x).mpr e,coneCylinder_point]
  obtain ⟨L,l,lp⟩ := descendFamily Q F z
  have start (y) : L (0,y) = coneInclusion a y := by
    rcases casesPiece Q y with rfl|⟨x,rfl⟩
    · exact (lp 0).trans (coneInclusion a).point_eq.symm
    exact (l 0 x).trans (h₀ x)
  have track (s x) : L (s,a x) = coneCylinder a (s,x) := by
    rcases casesPiece P x with rfl|⟨y,rfl⟩
    · rw [a.point_eq,lp,coneCylinder_point]
    rw [ha,l]
    exact hF s y
  obtain ⟨D,hd,hk⟩ := quotientCone (A := P.obj) (X := Q.obj) (Y := R.obj)
    a b quot ker zero L start track
  exact ⟨⟨a,D,sus,hk⟩,ha,fun x => (hd _).trans (hb x)⟩
end

open P202.Homology.CellLocalization P202.Topology KTheoryFoundations.RelativeObstructionStages

lemma extendsSubcomplex {X : Type u} [TopologicalSpace X] {U V : Set X} (h : U ⊆ V)
    [CWStructure ↥V] (D : Subcomplex ↥V) (e : ∀ x : V, x ∈ D.carrier ↔ x.val ∈ U) :
    ExtendsAlong U V h := by
  intro Z _ f H h₀
  let a : C(↥D,↥U) := ⟨fun x => ⟨x.val.val,(e _).mp x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let k : C(I × ↥D,Z) := ⟨fun p => H (p.1,a p.2),
    H.continuous.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd))⟩
  obtain ⟨_,L,l⟩ := cwHomotopyExtension ↥V Z D f
    ⟨fun x => k (1,x),k.continuous.comp (continuous_const.prodMk continuous_id)⟩
    { toContinuousMap := k, map_zero_left := fun x => h₀ (a x), map_one_left := fun _ => rfl }
  exact ⟨L.toContinuousMap,L.apply_zero,fun s x => l s ⟨⟨x.val,h x.property⟩,(e _).mpr x.property⟩⟩

lemma skeletonPair {X : Type u} [TopologicalSpace X] [CWStructure X] (m n : ℕ) :
    ∃ (_ : CWStructure ↥(skeletonLT X n)) (D : Subcomplex ↥(skeletonLT X n)),
      ∀ x : skeletonLT X n, x ∈ D.carrier ↔ x.val ∈ skeletonLT X m := by
  generalize hv : skeletonLT X n = V at *
  let D := skeletalSubcomplex X n
  have e : V = D.carrier := hv.symm.trans (skeletalSubcomplex_carrier X n).symm
  subst e
  let := subcomplexCWStructure D
  refine ⟨subcomplexCWStructure D,skeletalSubcomplex ↥D m,?_⟩
  intro x
  rw [skeletalSubcomplex_carrier ↥D m]
  simp only [skeletonLT,Set.mem_iUnion]
  constructor
  · rintro ⟨j,hj,c,y,hy⟩
    exact ⟨j,hj,(show D.cells j from c).val,y,congrArg Subtype.val hy⟩
  · rintro ⟨j,hj,c,y,hy⟩
    have hx : x.val ∈ skeletonLT X n := (skeletalSubcomplex_carrier X n).le x.property
    simp only [skeletonLT,Set.mem_iUnion] at hx
    obtain ⟨k,hk,d,z,hz⟩ := hx
    have eq : (⟨j,c⟩ : Σ i, Cell X i) = ⟨k,d⟩ :=
      CWStructure.disjoint_interiors.elim_set (Set.mem_univ _) (Set.mem_univ _) x.val ⟨y,hy⟩ ⟨z,hz⟩
    have hjn : j < n := lt_of_eq_of_lt (show j = k from congrArg Sigma.fst eq) hk
    exact ⟨j,hj,(show D.cells j from ⟨c,hjn⟩),y,Subtype.ext hy⟩

lemma extendsSkeleton {X : Type u} [TopologicalSpace X] [CWStructure X] (m n : ℕ)
    (h : skeletonLT X m ⊆ skeletonLT X n) :
    ExtendsAlong (skeletonLT X m) (skeletonLT X n) h := by
  obtain ⟨_,D,e⟩ := skeletonPair (X := X) m n
  exact extendsSubcomplex h D e

lemma extendsWhole (B : FinCW.{u}) (p : ℤ) (h : sk B p ⊆ Set.univ) :
    ExtendsAlong (sk B p) Set.univ h := by
  intro Z _ f H h₀
  let D := skeletalSubcomplex B.X (p+1).toNat
  have e : D.carrier = sk B p := skeletalSubcomplex_carrier _ _
  let a : C(↥D,↥(sk B p)) := ⟨fun x => ⟨x.val,e.le x.property⟩,continuous_subtype_val.subtype_mk _⟩
  let k : C(I × ↥D,Z) := ⟨fun z => H (z.1,a z.2),
    H.continuous.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd))⟩
  obtain ⟨_,L,l⟩ := cwHomotopyExtension B.X Z D
    ⟨fun x => f ⟨x,trivial⟩,f.continuous.comp (continuous_id.subtype_mk _)⟩
    ⟨fun x => k (1,x),k.continuous.comp (continuous_const.prodMk continuous_id)⟩
    { toContinuousMap := k, map_zero_left := fun x => h₀ (a x), map_one_left := fun _ => rfl }
  exact ⟨⟨fun z => L (z.1,z.2.val),L.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩,
    fun y => L.apply_zero y.val,fun s x => l s ⟨x.val,e.ge x.property⟩⟩

lemma coTriangle (B : FinCW.{u}) (p : ℤ)
    (L : Piece (sk B p) (sk B (p-1)))
    (Q : ∀ s, Piece (Set.univ : Set B.X) (sk B (s-1)))
    (sus : IsObject (suspension L.obj.val)) :
    ∃ t : Triangle L.obj (Q p).obj (Q (p+1)).obj,
      (∀ a, t.f (L.atPt a) = (Q p).atPt ⟨a.val,trivial⟩) ∧
      ∀ x, t.g ((Q p).atPt x) = (Q (p+1)).atPt x := by
  generalize Q (p+1) = R
  revert R
  rw [add_sub_cancel_right]
  intro R
  exact pieceTriangle L (Q p) R (Set.subset_univ _) (skeletonLT_mono (by omega))
    (extendsWhole B p _) sus

lemma hoTriangle (B : FinCW.{u}) (p : ℤ)
    (S : ∀ s, Piece (sk B (-s)) ∅)
    (L : Piece (sk B (-p)) (sk B (-p-1)))
    (sus : IsObject (suspension (S (p+1)).obj.val)) :
    ∃ t : Triangle (S (p+1)).obj (S p).obj L.obj,
      (∀ x : sk B (-(p+1)), ∃ y : sk B (-p), y.val = x.val ∧ t.f ((S (p+1)).atPt x) = (S p).atPt y) ∧
      ∀ x, t.g ((S p).atPt x) = L.atPt x := by
  revert L
  rw [show -p-1 = -(p+1) by omega]
  intro L
  obtain ⟨t,a,b⟩ := pieceTriangle (S (p+1)) (S p) L (skeletonLT_mono (by omega))
    (Set.empty_subset _) (extendsSkeleton _ _ _) sus
  exact ⟨t,fun x => ⟨_,rfl,a x⟩,b⟩

open JointTopology.Homotopy Topology Set

lemma objectOfCells {X : BasedSpace.{u}} (D : Spaces.basedCells X) : IsObject X :=
  let _ : CWStructure X := D.val
  ⟨⟨C1_6.cwGenerated X,weakHausdorff_of_t2⟩,⟨D⟩⟩

lemma suspObj (A : CW.{u}) : IsObject (suspension A.val) :=
  objectOfCells (FiniteMaps.suspCells A.property.2.some).choose

section
variable (X : Type u) [TopologicalSpace X] [CWStructure X]
abbrev Plus := X ⊕ (PUnit : Type u)
abbrev vertex : Plus X := .inr .unit

@[instance_reducible] def plusCells : CellStructure (Plus X) where
  Cell n := PLift (n = 0) ⊕ Cell X n
  characteristic n := Sum.elim (fun _ => ContinuousMap.const _ (vertex X))
    (fun c => ⟨fun x => Sum.inl (characteristic X n c x),
      continuous_inl.comp (characteristic X n c).continuous⟩)

attribute [local instance] plusCells

abbrev newCell : Cell (Plus X) 0 := .inl ⟨rfl⟩
abbrev old : (Σ n, Cell X n) → Σ n, Cell (Plus X) n :=
  fun c => ⟨c.1,.inr c.2⟩

lemma newMem : vertex X ∈ openCell (Plus X) 0 (newCell X) := ⟨⟨0,by simp⟩,rfl⟩
lemma oldMem (c : Σ n, Cell X n) {x : X} (e : x ∈ openCell X c.1 c.2) :
    Sum.inl x ∈ openCell (Plus X) (old X c).1 (old X c).2 := by
  obtain ⟨y,rfl⟩ := e
  exact ⟨y,rfl⟩

@[instance_reducible] def plusStructure : CWStructure (Plus X) := by
  classical
  apply cwStructureOfWeak
  · rintro n (⟨⟨rfl⟩⟩|c)
    · exact IsEmbedding.of_subsingleton _
    exact IsEmbedding.inl.comp (CWStructure.interior_embedding n c)
  · rintro ⟨n,c⟩ _ ⟨m,d⟩ _ h
    apply disjoint_left.mpr
    rintro _ ⟨y,rfl⟩ ⟨z,e⟩
    apply h
    rcases c with ⟨⟨rfl⟩⟩|c <;> rcases d with ⟨⟨rfl⟩⟩|d
    · rfl
    · cases e
    · cases e
    apply congrArg (old X) (a₁ := ⟨n,c⟩) (a₂ := ⟨m,d⟩)
    exact CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _
      ⟨y,rfl⟩ ⟨z,Sum.inl.inj e⟩
  · apply eq_univ_of_forall
    rintro (x|⟨⟩)
    · have hx : x ∈ ⋃ n, ⋃ c, openCell X n c := by rw [CWStructure.cover]; trivial
      obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨_,_,oldMem X ⟨n,c⟩ hc⟩
    exact mem_iUnion₂.mpr ⟨_,_,newMem X⟩
  · rintro n (⟨⟨rfl⟩⟩|c) y _
    · have hy := y.property
      rw [Metric.mem_sphere,Subsingleton.elim y.val 0,dist_self] at hy
      exact (zero_ne_one hy).elim
    have hy := CWStructure.boundary_lands n c (mem_univ y)
    simp only [skeletonLT,mem_iUnion] at hy ⊢
    obtain ⟨k,hk,d,hd⟩ := hy
    exact ⟨k,hk,_,oldMem X ⟨k,d⟩ hd⟩
  · rintro n (⟨⟨rfl⟩⟩|c)
    · refine ⟨{⟨0,newCell X⟩},?_⟩
      rintro _ ⟨x,rfl⟩
      exact mem_iUnion₂.mpr ⟨⟨0,newCell X⟩,by simp,newMem X⟩
    obtain ⟨F,hF⟩ := CWStructure.closure_finite n c
    refine ⟨F.image (old X),?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨d,hd,hx⟩ := mem_iUnion₂.mp (hF ⟨x,rfl⟩)
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ hd,oldMem X d hx⟩
  · intro S
    exact ⟨fun h n c => h.preimage (characteristic _ n c).continuous,
      fun h => isClosed_sum_iff.mpr ⟨(CWStructure.weak_topology _).mpr
        (fun n c => h n (.inr c)),isClosed_discrete _⟩⟩

lemma plusObj : IsObject (Spaces.plus (TopCat.of X)) :=
  objectOfCells ⟨plusStructure X,newCell X,newMem X⟩
end

lemma pointCells :
    ∃ (_ : CWStructure (PUnit : Type u)), (∀ n : ℕ, n ≠ 0 → IsEmpty (Cell (PUnit : Type u) n)) ∧
      ∃ c : Cell (PUnit : Type u) 0, PUnit.unit ∈ openCell _ 0 c := by
  let X := (PUnit : Type u)
  let : CellStructure X :=
    { Cell := fun n => ULift.{u} (PLift (n = 0))
      characteristic := fun _ _ => ContinuousMap.const _ PUnit.unit }
  let c : Cell X 0 := ⟨⟨rfl⟩⟩
  have all (x : X) : x ∈ openCell X 0 c := ⟨⟨0,by simp⟩,Subsingleton.elim _ _⟩
  let d : CWStructure X := by
    apply cwStructureOfWeak
    · rintro n ⟨⟨rfl⟩⟩
      exact IsEmbedding.of_subsingleton _
    · rintro ⟨n,⟨⟨rfl⟩⟩⟩ _ ⟨m,⟨⟨rfl⟩⟩⟩ _ h
      exact (h rfl).elim
    · exact eq_univ_of_forall fun x => mem_iUnion₂.mpr ⟨_,_,all x⟩
    · rintro n ⟨⟨rfl⟩⟩ y _
      have hy := y.property
      rw [Metric.mem_sphere,Subsingleton.elim y.val 0,dist_self] at hy
      exact (zero_ne_one hy).elim
    · intro n a
      exact ⟨{⟨0,c⟩},fun x _ => mem_iUnion₂.mpr ⟨⟨0,c⟩,by simp,all x⟩⟩
    · exact fun S => ⟨fun h n i => h.preimage (characteristic _ n i).continuous,
        fun _ => isClosed_discrete _⟩
  exact ⟨d,fun _ hn => ⟨fun c => hn c.down.down⟩,c,all _⟩

lemma pointObj : IsObject pt.{u} := @plusObj _ _ pointCells.choose

abbrev oneSpace : CW.{u} :=
  ⟨zeroSpace,objectOfCells ⟨pointCells.choose,pointCells.choose_spec.2⟩⟩

lemma pieceExists {X : Type u} [TopologicalSpace X] (V W : Set X) [CWStructure ↥V]
    (D : Subcomplex ↥V) (hd : ∀ x : V, x ∈ D.carrier ↔ x.val ∈ W) :
    Nonempty (Piece V W) := by
  classical
  by_cases h : Nonempty ↥D
  · let a := h.some
    let π := HCWQuotient.proj D.carrier
    let Y := based (HCWQuotient.Collapse D.carrier) (π a.val)
    obtain ⟨⟨hq,he⟩,d,e,hv,_⟩ := HCWQuotient.canonical D a
    have hy : IsObject Y := objectOfCells ⟨d,e 0 (.inl ⟨rfl⟩),⟨0,by simp⟩,hv _⟩
    let q : BasedMap (Spaces.plus (TopCat.of ↥V)) Y :=
      ⟨⟨Sum.elim π (fun _ => Y.point),hq.continuous.sumElim continuous_const⟩,rfl⟩
    refine ⟨⟨⟨Y,hy⟩,q,?_,?_,?_⟩⟩
    · apply isQuotientMap_iff_isClosed.mpr
      refine ⟨?_,fun S => ⟨fun hs => hs.preimage q.hom.continuous,fun hs => ?_⟩⟩
      · intro y; obtain ⟨x,hx⟩ := hq.surjective y; exact ⟨.inl x,hx⟩
      exact ((isQuotientMap_iff_isClosed.mp hq).2 S).mpr (hs.preimage continuous_inl)
    · intro x
      change π x = π a.val ↔ _
      rw [he,← hd]
      exact ⟨fun w => w.elim (fun l => l.symm ▸ a.property) And.left,
        fun w => .inr ⟨w,a.property⟩⟩
    · exact fun x y w => ((he x y).mp w).imp id (fun e => (hd x).mp e.1)
  · refine ⟨⟨⟨_,plusObj ↥V⟩,BasedMap.id _,.id,?_,?_⟩⟩
    · intro x
      exact ⟨(fun e => by cases e),fun w => (h ⟨⟨x,(hd x).mpr w⟩⟩).elim⟩
    exact fun _ _ w => .inl (Sum.inl.inj w)

lemma bounded (B : FinCW.{u}) : ∃ n, skeletonLT B.X n = Set.univ := by
  let := B.fin
  obtain ⟨m,hm⟩ := (Set.finite_range (Sigma.fst (β := fun n => Cell B.X n))).bddAbove
  refine ⟨m+1,eq_univ_of_forall fun x => ?_⟩
  have hx : x ∈ ⋃ n, ⋃ c, openCell B.X n c := by rw [CWStructure.cover]; trivial
  obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp hx
  simp only [skeletonLT,mem_iUnion]
  exact ⟨n,Nat.lt_succ_of_le (hm ⟨⟨n,c⟩,rfl⟩),c,hc⟩

lemma layerExists (B : FinCW.{u}) (p : ℤ) : Nonempty (Piece (sk B p) (sk B (p-1))) := by
  obtain ⟨_,D,e⟩ := skeletonPair (X := B.X) (p-1+1).toNat (p+1).toNat
  exact pieceExists _ _ D e

lemma quotientExists (B : FinCW.{u}) (p : ℤ) :
    Nonempty (Piece (Set.univ : Set B.X) (sk B (p-1))) := by
  obtain ⟨n,h⟩ := bounded B
  rw [← h]
  obtain ⟨_,D,e⟩ := skeletonPair (X := B.X) (p-1+1).toNat n
  exact pieceExists _ _ D e

lemma skeletonObj (B : FinCW.{u}) (p : ℤ) :
    IsObject (Spaces.plus (TopCat.of ↥(sk B p))) := by
  obtain ⟨d,_⟩ := skeletonPair (X := B.X) 0 (p+1).toNat
  exact @plusObj _ _ d

def rawPiece {X : Type u} [TopologicalSpace X] (V : Set X)
    (h : IsObject (Spaces.plus (TopCat.of ↥V))) : Piece V ∅ where
  obj := ⟨_,h⟩
  q := .id _
  quot := .id
  base x := ⟨(fun e => by cases e),fun w => w.elim⟩
  sep _ _ w := .inl (Sum.inl.inj w)

def fullPiece (B : FinCW.{u}) : Piece (Set.univ : Set B.X) ∅ where
  obj := ⟨_,plusObj B.X⟩
  q := TheoriesSpec.plusMap (A := TopCat.of ↥(Set.univ : Set B.X)) (X := TopCat.of B.X)
    ⟨Subtype.val,continuous_subtype_val⟩
  quot := by
    let e := (Homeomorph.Set.univ B.X).sumCongr (Homeomorph.refl (PUnit : Type u))
    have eq : (TheoriesSpec.plusMap (A := TopCat.of ↥(Set.univ : Set B.X))
        (X := TopCat.of B.X) ⟨Subtype.val,continuous_subtype_val⟩).hom.toFun = ⇑e := by
      funext x; cases x <;> rfl
    exact eq.symm ▸ e.isQuotientMap
  base x := ⟨(fun e => by cases e),fun w => w.elim⟩
  sep _ _ w := .inl (Subtype.ext (Sum.inl.inj w))

lemma relativeCone (B : FinCW.{u}) (p : ℤ)
    (Q : Piece (Set.univ : Set B.X) (sk B (p-1))) :
    ∃ D : ConeModel (A := ⟨_,skeletonObj B (p-1)⟩) (X := ⟨_,plusObj B.X⟩) (incl B p) Q.obj,
      (∀ z, D.fromCone (coneCylinder (incl B p) z) = Q.obj.val.point) ∧
      ∀ x : B.X, D.fromCone (coneInclusion (incl B p) (.inl x)) = Q.atPt ⟨x,trivial⟩ := by
  let A := rawPiece _ (skeletonObj B (p-1))
  obtain ⟨t,hi,hq⟩ := pieceTriangle A (fullPiece B) Q (Set.subset_univ _)
    (empty_subset _) (extendsWhole B _ _) (suspObj A.obj)
  have e : t.f = incl B p := BasedMap.ext (onPiece A t.f (incl B p) hi)
  rcases t with ⟨f,d,s,k⟩
  change f = incl B p at e
  subst f
  exact ⟨d,k,fun x => hq ⟨x,trivial⟩⟩

theorem geometryExists (B : FinCW.{u}) : Nonempty (Geometry B) := by
  let Q := fun p => (quotientExists B p).some
  let S := fun p : ℤ => rawPiece _ (skeletonObj B (-p))
  let L := fun p => (layerExists B p).some
  choose rel kill proj using fun p => relativeCone B p (Q p)
  choose co cf cg using fun p => coTriangle B p (L p) Q (suspObj (L p).obj)
  choose ho hf hg using fun p => hoTriangle B p S (L (-p)) (suspObj (S (p+1)).obj)
  exact ⟨⟨Q,plusObj B.X,fun p => skeletonObj B (p-1),rel,kill,proj,S,L,co,ho,cf,cg,hf,hg⟩⟩

def geometry (B : FinCW.{u}) : Geometry B := (geometryExists B).some

open private uniqueInterior from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWQuotient

section
variable {X : Type u} [TopologicalSpace X] [CWStructure X] {n : ℕ}
  (P : Piece (skeletonLT X (n+1)) (skeletonLT X n))

abbrev cellDisk (c : Cell X n) := P.atPt ∘ diskToSkeleton X CWStructure.boundary_lands n c

/-- The disk quotient presentation also works for the zero-skeleton, or when there
are no cells. The basepoint is present even if there is nothing to collapse. -/
lemma layerWedge : HCWQuotient.Wedge P.obj.val.point (cellDisk P) := by
  have oldBase (x : skeletonLT X n) :
      P.atPt (oldSkeletonInclusion X n x) = P.obj.val.point := (P.base _).mpr x.property
  have outside (c : Cell X n) (z : OpenDisk n) :
      interiorMap X n c z ∉ skeletonLT X n :=
    fun h => disjoint_left.mp (openCellDisjointSkeletonLT n c) ⟨z,rfl⟩ h
  have att := CWStructure.attachment_quotient (X := X) n
  refine ⟨isQuotientMap_iff_isClosed.mpr ⟨?_,?_⟩,?_,?_,?_⟩
  · intro y
    rcases casesPiece P y with rfl|⟨x,rfl⟩
    · exact ⟨.inl (),rfl⟩
    obtain ⟨w,rfl⟩ := att.surjective x
    rcases w with x|z
    · exact ⟨.inl (),(oldBase x).symm⟩
    exact ⟨.inr z,rfl⟩
  · intro D
    have e : IsClosed D ↔ IsClosed (P.atPt ⁻¹' D) := by
      rw [← P.quot.isClosed_preimage]
      let S : Set (↥(skeletonLT X (n+1)) ⊕ (PUnit : Type u)) := P.q ⁻¹' D
      exact Iff.trans (show IsClosed S ↔ _ from isClosed_sum_iff)
        (and_iff_left (isClosed_discrete _))
    rw [e,← att.isClosed_preimage,isClosed_sum_iff,isClosed_sum_iff]
    have l : IsClosed ((P.atPt ∘ oldSkeletonInclusion X n) ⁻¹' D) := by
      rw [show P.atPt ∘ oldSkeletonInclusion X n = fun _ => P.obj.val.point from funext oldBase]
      by_cases h : P.obj.val.point ∈ D <;> simp [Set.preimage,h]
    exact ⟨fun h => ⟨isClosed_discrete _,h.2⟩,fun h => ⟨l,h.2⟩⟩
  · exact fun c z => (P.base _).mpr (CWStructure.boundary_lands n c (mem_univ z))
  · exact fun c z e => outside c z ((P.base _).mp e)
  · rintro ⟨c,z⟩ ⟨d,w⟩ e
    have l : interiorMap X n c z = interiorMap X n d w :=
      congrArg Subtype.val ((P.sep _ _ e).resolve_right (outside c z))
    exact Prod.ext (uniqueInterior l).1 (uniqueInterior l).2
end

lemma negLayer {B : FinCW.{u}} (G : Geometry B) (p : ℤ) (hp : p < 0) :
    Subsingleton (G.L p).obj.val := by
  have e (x : (G.L p).obj.val) : x = (G.L p).obj.val.point := by
    rcases casesPiece (G.L p) x with h|⟨y,_⟩
    · exact h
    have h := y.property
    simp only [sk,skeletonLT,mem_iUnion] at h
    obtain ⟨n,hn,_⟩ := h
    omega
  exact ⟨fun x y => (e x).trans (e y).symm⟩

open JointGeometry.StableExact.Specs
open private sphereIdentityLoop_fibers sphereIdentityLoop_surj_or_point
  sphereIdentityLoop_eq_point from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

lemma transferObj {X Y : BasedSpace.{u}} (e : X ≃ₜ Y) (he : e X.point = Y.point)
    (hx : IsObject X) : IsObject Y := by
  obtain ⟨d,c,z,h⟩ := hx.2.some
  let := d
  obtain ⟨w,hw⟩ := HCWCylinder.transfer e
  obtain ⟨a,ha⟩ := HCWCylinder.charts hw 0 c
  exact objectOfCells ⟨w,a,z,(ha _).trans ((congrArg e h).trans he)⟩

open IncidenceIntegral (diskSphere skUpper)
abbrev sphere (n : ℕ) := IncidenceIntegral.sphStage.{u} n

def pointHomeo : pt.{u} ≃ₜ sphere.{u} 0 where
  toFun := Sum.elim (fun _ => ULift.up true) (fun _ => ULift.up false)
  invFun x := if x.down then .inl .unit else .inr .unit
  left_inv := by rintro (⟨⟩|⟨⟩) <;> rfl
  right_inv := by rintro ⟨_|_⟩ <;> rfl
  continuous_toFun := continuous_const.sumElim continuous_const
  continuous_invFun := by let : DiscreteTopology (sphere.{u} 0) := inferInstanceAs (DiscreteTopology (ULift.{u} Bool)); exact continuous_of_discreteTopology

lemma sphereObj (n : ℕ) : IsObject (sphere.{u} n) :=
  objectOfCells (IncidenceIntegral.sphereCells n).some

abbrev sph (n : ℕ) : CW.{u} := ⟨_,sphereObj n⟩

section
variable {n : ℕ} {J : Type u} {Y : BasedSpace.{u}} {f : J → Disk n → Y}
  (hw : HCWQuotient.Wedge Y.point f)

def diskChart (n : ℕ) := (HCubeSphere.disk n).choose

lemma diskBoundary (x : Disk n) : diskSphere.{u} n x = (sphere n).point ↔
    x.val ∈ P202.Cellular.Sphere n := by
  have h := (HCubeSphere.disk n).choose_spec ((diskChart n).symm x)
  change ((diskChart n) _).val ∈ _ ↔ _ at h
  rw [Homeomorph.apply_symm_apply] at h
  exact Iff.trans ⟨sphereIdentityLoop_eq_point n _,GenLoop.boundary _ _⟩ h.symm

def diskPlus (n : ℕ) : C(Unit ⊕ Disk n,sphere.{u} n) :=
  ⟨Sum.elim (fun _ => (sphere n).point) (diskSphere n),
    continuous_const.sumElim (diskSphere n).continuous⟩

lemma diskPlusQuot (n : ℕ) : IsQuotientMap (diskPlus.{u} n) := by
  let := (sphereObj.{u} n).2.some.val.hausdorff
  apply IsQuotientMap.of_surjective_continuous _ (diskPlus n).continuous
  intro y
  rcases sphereIdentityLoop_surj_or_point n y with rfl|⟨v,rfl⟩
  · exact ⟨.inl (),rfl⟩
  refine ⟨.inr (diskChart n v),?_⟩
  change sphereIdentityLoop n ((diskChart n).symm (diskChart n v)) = _
  rw [Homeomorph.symm_apply_apply]

include hw in
lemma factorDisk (j : J) : ∃ a : BasedMap (sphere n) Y, ∀ x, a (diskSphere n x) = f j x := by
  have c : Continuous (f j) := hw.1.continuous.comp (continuous_inr.comp
    (continuous_sigmaMk (i := j)))
  let g : C(Unit ⊕ Disk n,Y) := ⟨Sum.elim (fun _ => Y.point) (f j),
    continuous_const.sumElim c⟩
  have hz (x : Disk n) (h : diskSphere.{u} n x = (sphere n).point) : f j x = Y.point :=
    hw.2.1 j ⟨x.val,(diskBoundary x).mp h⟩
  have ker : Function.FactorsThrough g (diskPlus.{u} n) := by
    rintro (⟨⟩|x) (⟨⟩|y) h
    · rfl
    · exact (hz y h.symm).symm
    · exact hz x h
    rcases sphereIdentityLoop_fibers n ((diskChart n).symm x) ((diskChart n).symm y) h with
      e|⟨l,r⟩
    · rw [(diskChart n).symm.injective e]
    exact (hz x (GenLoop.boundary _ _ l)).trans (hz y (GenLoop.boundary _ _ r)).symm
  have q := diskPlusQuot.{u} n
  exact ⟨⟨q.lift g ker,DFunLike.congr_fun (q.lift_comp g ker) (.inl ())⟩,
    fun x => DFunLike.congr_fun (q.lift_comp g ker) (.inr x)⟩

abbrev bouquet (J : Type u) (n : ℕ) := wedgeSpace (fun _ : J => sphere.{u} n)
abbrev insertSphere (n : ℕ) (j : J) := wedgeInclusion (fun _ : J => sphere.{u} n) j

def wedgeDesc {Z : BasedSpace.{u}} (a : J → BasedMap (sphere n) Z) :
    BasedMap (bouquet J n) Z := by
  let g : C((PUnit : Type u) ⊕ (Σ _ : J, sphere.{u} n),Z) :=
    ⟨Sum.elim (fun _ => Z.point) (fun p => a p.1 p.2),
      continuous_const.sumElim (continuous_sigma fun j => (a j).hom.continuous)⟩
  exact ⟨⟨Quot.lift g (by rintro _ _ ⟨j,rfl,rfl⟩; exact (a j).point_eq),
    continuous_quot_lift _ g.continuous⟩,rfl⟩

lemma wedgeExt {Z : BasedSpace.{u}} {a b : BasedMap (bouquet J n) Z}
    (h : ∀ j x, a (insertSphere n j x) = b (insertSphere n j x)) : a = b := by
  apply BasedMap.ext
  rintro ⟨x|⟨j,x⟩⟩
  · exact a.point_eq.trans b.point_eq.symm
  exact h j x

include hw in
lemma wedgeHomeo : ∃ e : bouquet J n ≃ₜ Y, e (bouquet J n).point = Y.point ∧
    ∀ j x, e (insertSphere n j (diskSphere n x)) = f j x := by
  choose a ha using factorDisk hw
  let d := wedgeDesc a
  let k : C(Unit ⊕ (Σ _ : J, Disk n),bouquet J n) :=
    ⟨Sum.elim (fun _ => (bouquet J n).point)
      (fun p => insertSphere n p.1 (diskSphere n p.2)),
      continuous_const.sumElim (continuous_sigma fun j =>
        (insertSphere n j).hom.continuous.comp (diskSphere n).continuous)⟩
  let r := Sum.elim (fun _ : Unit => Y.point) (fun p : Σ _ : J, Disk n => f p.1 p.2)
  have casesDisk (x : Unit ⊕ (Σ _ : J, Disk n)) :
      (r x = Y.point ∧ k x = (bouquet J n).point) ∨
      ∃ j z, x = .inr ⟨j,interiorInclusion n z⟩ := by
    rcases x with _|⟨j,y⟩
    · exact .inl ⟨rfl,rfl⟩
    rcases lt_or_eq_of_le (Metric.mem_closedBall.mp y.property) with l|l
    · exact .inr ⟨j,⟨y.val,Metric.mem_ball.mpr l⟩,rfl⟩
    have hy : y.val ∈ P202.Cellular.Sphere n := Metric.mem_sphere.mpr l
    exact .inl ⟨hw.2.1 j ⟨y.val,hy⟩,(congrArg (insertSphere n j)
      ((diskBoundary y).mpr hy)).trans (insertSphere n j).point_eq⟩
  have ker : Function.FactorsThrough k r := by
    intro x y h
    rcases casesDisk x with ⟨hx,hk⟩|⟨j,z,rfl⟩ <;>
      rcases casesDisk y with ⟨hy,hl⟩|⟨i,w,rfl⟩
    · exact hk.trans hl.symm
    · exact (hw.2.2.1 i w (h.symm.trans hx)).elim
    · exact (hw.2.2.1 j z (h.trans hy)).elim
    · have he : (j,z) = (i,w) := hw.2.2.2 h
      cases he
      rfl
  let R : C(Unit ⊕ (Σ _ : J, Disk n),Y) := ⟨r,hw.1.continuous⟩
  have hr : IsQuotientMap R := hw.1
  let b := hr.lift k ker
  have hb (x) : b (r x) = k x := DFunLike.congr_fun (hr.lift_comp k ker) x
  have bp : b Y.point = (bouquet J n).point := hb (.inl ())
  have left (x) : b (d x) = x := by
    induction x using Quot.ind with
    | _ x =>
      rcases x with _|⟨j,y⟩
      · exact bp
      change b (a j y) = insertSphere n j y
      obtain ⟨v,rfl⟩ := (diskPlusQuot n).surjective y
      rcases v with _|z
      · change b (a j (sphere n).point) = insertSphere n j (sphere n).point
        rw [(a j).point_eq,bp,(insertSphere n j).point_eq]
      change b (a j (diskSphere n z)) = _
      rw [ha]
      exact hb (.inr ⟨j,z⟩)
  have right (y) : d (b y) = y := by
    obtain ⟨x,rfl⟩ := (show Function.Surjective r from hw.1.surjective) y
    rw [hb]
    rcases x with _|⟨j,z⟩
    · rfl
    exact ha j z
  exact ⟨⟨⟨d,b,left,right⟩,d.hom.continuous,b.continuous⟩,rfl,ha⟩
end

section
variable {A X : CW.{u}} (T : Theory.{u}) (U : Homology.Theory.{u})

def coIso (n : ℤ) (a : BasedMap A.val X.val) (b : BasedMap X.val A.val)
    (l : b.comp a = .id _) (r : a.comp b = .id _) : T.H n X ≃+ T.H n A where
  toFun := pull T n A X a
  invFun := pull T n X A b
  left_inv x := by
    have e := T.composition n (X := X) (Y := A) (Z := X) b a
    rw [r,T.identity] at e
    exact DFunLike.congr_fun e.symm x
  right_inv x := by
    have e := T.composition n (X := A) (Y := X) (Z := A) a b
    rw [l,T.identity] at e
    exact DFunLike.congr_fun e.symm x
  map_add' := map_add _

def hoIso (n : ℤ) (a : BasedMap A.val X.val) (b : BasedMap X.val A.val)
    (l : b.comp a = .id _) (r : a.comp b = .id _) : U.H n A ≃+ U.H n X where
  toFun := push U n A X a
  invFun := push U n X A b
  left_inv x := by
    have e := U.composition n (X := A) (Y := X) (Z := A) a b
    rw [l,U.identity] at e
    exact DFunLike.congr_fun e.symm x
  right_inv x := by
    have e := U.composition n (X := X) (Y := A) (Z := X) b a
    rw [r,U.identity] at e
    exact DFunLike.congr_fun e.symm x
  map_add' := map_add _

abbrev star : CW.{u} := ⟨_,pointObj⟩
abbrev forward (e : A.val ≃ₜ X.val) (h : e A.val.point = X.val.point) :
    BasedMap A.val X.val := ⟨⟨e,e.continuous⟩,h⟩
abbrev backward (e : A.val ≃ₜ X.val) (h : e A.val.point = X.val.point) :
    BasedMap X.val A.val := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr h.symm⟩

def coHomeo (n : ℤ) (e : A.val ≃ₜ X.val) (h : e A.val.point = X.val.point) :
    T.H n X ≃+ T.H n A :=
  coIso T n (forward (A := A) (X := X) e h) (backward (A := A) (X := X) e h)
    (BasedMap.ext e.symm_apply_apply) (BasedMap.ext e.apply_symm_apply)

def hoHomeo (n : ℤ) (e : A.val ≃ₜ X.val) (h : e A.val.point = X.val.point) :
    U.H n A ≃+ U.H n X :=
  hoIso U n (forward (A := A) (X := X) e h) (backward (A := A) (X := X) e h)
    (BasedMap.ext e.symm_apply_apply) (BasedMap.ext e.apply_symm_apply)

def coShift (t : ℤ) : ∀ (s : ℕ) (n : ℤ), n = s+t → T.H t star ≃+ T.H n (sph s)
  | 0,n,h => by
    rw [show n = t by omega]
    exact (coHomeo T t (A := star) (X := sph 0) pointHomeo rfl).symm
  | s+1,n,h => by
    rw [show n = (s+t)+1 by omega]
    exact (coShift t s (s+t) rfl).trans (T.shift (s+t) (sph s) (sphereObj (s+1)))

def hoShift (t : ℤ) : ∀ (s : ℕ) (n : ℤ), n = s+t → U.H t star ≃+ U.H n (sph s)
  | 0,n,h => by
    rw [show n = t by omega]
    exact hoHomeo U t (A := star) (X := sph 0) pointHomeo rfl
  | s+1,n,h => by
    rw [show n = (s+t)+1 by omega]
    exact (hoShift t s (s+t) rfl).trans (U.shift (s+t) (sph s) (sphereObj (s+1)))
end

open P202.Homology P202Specs.SingularChains P202Specs.CellularChains
open scoped TensorProduct Classical DirectSum

variable (B : FinCW.{u}) (s : ℕ)

abbrev below (B : FinCW) (s : ℕ) : sk B (s-1) = skeletonLT B.X s := by
  unfold sk
  simp

def diskAt (c : Cell B.X s) (z : Disk s) : ↥(sk B s) :=
  ⟨characteristic B.X s c z,(skUpper B s).ge
    (diskToSkeleton B.X CWStructure.boundary_lands s c z).property⟩

lemma layerHomeoAux (V : Set B.X) (h : V = skeletonLT B.X (s+1))
    (P : Piece V (sk B (s-1))) :
    ∃ e : bouquet (Cell B.X s) s ≃ₜ P.obj.val,
      e (bouquet (Cell B.X s) s).point = P.obj.val.point ∧
      ∀ j x, e (insertSphere s j (diskSphere s x)) = P.atPt
        ⟨characteristic B.X s j x,h.ge (diskToSkeleton B.X CWStructure.boundary_lands s j x).property⟩ := by
  subst V
  revert P
  rw [below]
  exact fun P => wedgeHomeo (layerWedge P)

lemma layerHomeo (G : Geometry B) :
    ∃ e : bouquet (Cell B.X s) s ≃ₜ (G.L s).obj.val,
      e (bouquet (Cell B.X s) s).point = (G.L s).obj.val.point ∧
      ∀ j x, e (insertSphere s j (diskSphere s x)) = (G.L s).atPt (diskAt B s j x) := by
  exact layerHomeoAux B s _ (skUpper B s) (G.L s)

private abbrev cellIso (B : FinCW.{u}) (s : ℕ) :=
  (cellularComplex B.X ℤ ℤ).extendXIso (degreeEmbedding 0)
    (i := s) (show (0 : ℤ) + s = s from zero_add _)

def coordinates : (Chains.cellularIntegral B.X).X s ≃ₗ[ℤ] (Cell B.X s →₀ ℤ) :=
  (cellIso B s).toLinearEquiv.trans (Chains.cellCoordinates B.X s)

def coCoordinates (A : Type u) [AddCommGroup A] :
    (Cell B.X s → A) ≃+ (Chains.cellularCochains B.X A).X s :=
  (Finsupp.llift A ℤ ℤ (Cell B.X s)).toAddEquiv.trans
    (LinearEquiv.arrowCongr (coordinates B s).symm (LinearEquiv.refl ℤ A)).toAddEquiv

set_option backward.isDefEq.respectTransparency false in
def hoCoordinates (A : Type u) [AddCommGroup A] :
    (Chains.cellularChains B.X A).X s ≃+ (Cell B.X s →₀ A) :=
  show ((Chains.cellularIntegral B.X).X s ⊗[ℤ] A) ≃+ (Cell B.X s →₀ A) from
  letI : Module ℤ ((Chains.cellularIntegral B.X).X s ⊗[ℤ] A) := TensorProduct.instModule
  letI : Module ℤ ((Cell B.X s →₀ ℤ) ⊗[ℤ] A) := TensorProduct.instModule
  ((coordinates B s).rTensor A).toAddEquiv.trans
    (TensorProduct.finsuppScalarLeft ℤ A (Cell B.X s)).toAddEquiv

variable (G : Geometry B)

def wedgeToLayer := (layerHomeo B s G).choose
lemma wedgeBase : wedgeToLayer B s G (bouquet (Cell B.X s) s).point = (G.L s).obj.val.point :=
  (layerHomeo B s G).choose_spec.1

lemma wedgeDisk (j : Cell B.X s) (x : Disk s) :
    wedgeToLayer B s G (insertSphere s j (diskSphere s x)) = (G.L s).atPt (diskAt B s j x) :=
  (layerHomeo B s G).choose_spec.2 j x

lemma wedgeObj (G : Geometry B) : IsObject (bouquet (Cell B.X s) s) :=
  transferObj (X := (G.L s).obj.val) (Y := bouquet (Cell B.X s) s)
    (wedgeToLayer B s G).symm
    ((wedgeToLayer B s G).symm_apply_eq.mpr (wedgeBase B s G).symm) (G.L s).obj.property

abbrev wedgeCW : CW.{u} := ⟨_,wedgeObj B s G⟩

def coLayer (T : Theory.{u}) (n t : ℤ) (shift : T.H t star ≃+ T.H n (sph s)) :
    T.H n (G.L s).obj ≃+ (CC star T B t).X s :=
  let F := fun _ : Cell B.X s => sph.{u} s
  let W := wedgeObj B s G
  let h := coHomeo T n (A := wedgeCW B s G) (X := (G.L s).obj)
    (wedgeToLayer B s G) (wedgeBase B s G)
  let e := AddEquiv.ofBijective (restrictions T.toGradedFunctor n F W) (T.wedge n F W)
  ((h.trans e).trans (AddEquiv.piCongrRight fun _ => shift.symm)).trans
    (coCoordinates B s (T.H t star))

def hoLayer (U : Homology.Theory.{u}) (n t : ℤ) (shift : U.H t star ≃+ U.H n (sph s)) :
    U.H n (G.L s).obj ≃+ (HC star U B t).X s :=
  let F := fun _ : Cell B.X s => sph.{u} s
  let W := wedgeObj B s G
  let h := hoHomeo U n (A := wedgeCW B s G) (X := (G.L s).obj)
    (wedgeToLayer B s G) (wedgeBase B s G)
  let e := AddEquiv.ofBijective (Homology.inclusions U.toGradedFunctor n F W) (U.wedge n F W)
  ((((h.symm.trans e.symm).trans
    (finsuppLEquivDirectSum ℤ (U.H n (sph s)) (Cell B.X s)).toAddEquiv.symm).trans
    (Finsupp.mapRange.addEquiv shift.symm)).trans (hoCoordinates B s (U.H t star)).symm)

lemma negCells (p : ℤ) (h : p < 0) : Subsingleton ((Chains.cellularIntegral B.X).X p) :=
  ModuleCat.subsingleton_of_isZero ((cellularComplex B.X ℤ ℤ).isZero_extend_X
    (degreeEmbedding 0) p (fun i => by change (0 : ℤ) + i ≠ p; omega))

def trivialIso (M N : Type u) [AddCommGroup M] [AddCommGroup N]
    [Subsingleton M] [Subsingleton N] : M ≃+ N where
  toFun _ := 0
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := Subsingleton.elim _ _

section
variable {B} (G : Geometry B)
abbrev edge (p : ℤ) := (connectingMap (G.co p)).comp (G.co (p+1)).f

lemma coFirst (T : Theory.{u}) (p n : ℤ) (x : T.H n (G.L p).obj) :
    (coDiagram G T).j (p+1) (n+1) ((coDiagram G T).k p n x) =
      pull T (n+1) (G.L (p+1)).obj (Susp (G.L p).obj (G.co p).sus) (edge G p)
        (T.shift n (G.L p).obj (G.co p).sus x) :=
  DFunLike.congr_fun (T.composition (n+1) (X := (G.L (p+1)).obj) (Y := (G.Q (p+1)).obj)
    (Z := Susp (G.L p).obj (G.co p).sus) (G.co (p+1)).f (connectingMap (G.co p))).symm _

abbrev dualEdge (p : ℤ) :=
  (suspMap (G.ho (p+1)).g).comp (connectingMap (G.ho p))

lemma hoFirstAux (U : Homology.Theory.{u}) (p n m : ℤ) (h : n = m+1)
    (x : U.H n (G.L (-p)).obj) :
    U.shift m (G.L (-(p+1))).obj (G.co (-(p+1))).sus
      (push U m (G.S (p+1)).obj (G.L (-(p+1))).obj (G.ho (p+1)).g
        (lower U (G.ho p) n m h x)) =
    push U (m+1) (G.L (-p)).obj (Susp (G.L (-(p+1))).obj (G.co (-(p+1))).sus)
      (dualEdge G p) (h ▸ x) := by
  subst n
  rw [show push U (m+1) _ _ (dualEdge G p) =
    (push U (m+1) (Susp (G.S (p+1)).obj (G.ho p).sus)
      (Susp (G.L (-(p+1))).obj (G.co (-(p+1))).sus) (suspMap (G.ho (p+1)).g)).comp
    (push U (m+1) (G.L (-p)).obj (Susp (G.S (p+1)).obj (G.ho p).sus)
      (connectingMap (G.ho p))) from U.composition (m+1) (X := (G.L (-p)).obj)
      (Y := Susp (G.S (p+1)).obj (G.ho p).sus)
      (Z := Susp (G.L (-(p+1))).obj (G.co (-(p+1))).sus)
      (connectingMap (G.ho p)) (suspMap (G.ho (p+1)).g)]
  unfold push
  rw [U.natural m (X := (G.S (p+1)).obj) (Y := (G.L (-(p+1))).obj)
    (G.ho (p+1)).g (G.ho p).sus (G.co (-(p+1))).sus]
  exact congrArg _ ((U.shift m (G.S (p+1)).obj (G.ho p).sus).apply_symm_apply
    (push U (m+1) (G.L (-p)).obj (Susp (G.S (p+1)).obj (G.ho p).sus)
      (connectingMap (G.ho p)) x))

lemma edgeSquare (p : ℤ) :
    ∃ (b : BasedMap (G.S p).obj.val (G.Q (-(p+1))).obj.val)
      (c : BasedMap (G.L (-p)).obj.val (G.Q (-(p+1)+1)).obj.val),
      Square (G.ho p) (G.co (-(p+1))) (G.ho (p+1)).g b c ∧
      ∀ x, c ((G.L (-p)).atPt x) = (G.Q (-(p+1)+1)).atPt ⟨x.val,trivial⟩ := by
  obtain ⟨b,hb⟩ := mapPiece (G.S p) (G.Q (-(p+1))) (ContinuousMap.id B.X)
    (fun _ _ => trivial) (fun _ h => h.elim)
  obtain ⟨c,hc⟩ := mapPiece (G.L (-p)) (G.Q (-(p+1)+1)) (ContinuousMap.id B.X)
    (fun _ _ => trivial) (by rw [show -(p+1)+1 = -p by omega]; exact fun _ h => h)
  refine ⟨b,c,⟨?_,?_⟩,hc⟩
  · apply onPiece (G.S (p+1)) (b.comp (G.ho p).f)
      ((G.co (-(p+1))).f.comp (G.ho (p+1)).g)
    intro x
    change b ((G.ho p).f _) = (G.co (-(p+1))).f ((G.ho (p+1)).g _)
    obtain ⟨y,ey,hy⟩ := G.hf p x
    rw [hy,hb,G.hg,G.cf]
    exact congrArg (G.Q (-(p+1))).atPt (Subtype.ext ey)
  · apply onPiece (G.S p) (c.comp (G.ho p).g) ((G.co (-(p+1))).g.comp b)
    intro x
    change c ((G.ho p).g _) = (G.co (-(p+1))).g (b _)
    rw [G.hg,hc,hb,G.cg]

lemma edgeEqAux (q r : ℤ) (h : r = q+1)
    (c : BasedMap (G.L r).obj.val (G.Q (q+1)).obj.val)
    (hc : ∀ x, c ((G.L r).atPt x) = (G.Q (q+1)).atPt ⟨x.val,trivial⟩) :
    HEq ((connectingMap (G.co q)).comp c) (edge G q) := by
  subst r
  rw [show c = (G.co (q+1)).f from BasedMap.ext
    (onPiece (G.L (q+1)) c _ (fun x => (hc x).trans (G.cf _ x).symm))]

lemma sameEdge (p : ℤ) :
    ∃ a : BasedMap (G.L (-p)).obj.val (suspension (G.L (-(p+1))).obj.val),
      HEq a (edge G (-(p+1))) ∧ a.hom.HomotopicRel (dualEdge G p).hom {(G.L (-p)).obj.val.point} := by
  obtain ⟨b,c,h,hc⟩ := edgeSquare G p
  exact ⟨_,edgeEqAux G (-(p+1)) (-p) (by omega) c hc,connectingNatural _ _ _ _ _ h⟩
end

section
variable {J K : Type u} {n : ℕ}

def renameWedge (e : J ≃ K) (n : ℕ) : bouquet J n ≃ₜ bouquet K n where
  toFun := wedgeDesc (fun j => insertSphere n (e j))
  invFun := wedgeDesc (fun k => insertSphere n (e.symm k))
  left_inv := by
    rintro ⟨_|⟨j,x⟩⟩
    · rfl
    change insertSphere n (e.symm (e j)) x = insertSphere n j x
    rw [e.symm_apply_apply]
  right_inv := by
    rintro ⟨_|⟨k,x⟩⟩
    · rfl
    change insertSphere n (e (e.symm k)) x = insertSphere n k x
    rw [e.apply_symm_apply]
  continuous_toFun := (wedgeDesc _).hom.continuous
  continuous_invFun := (wedgeDesc _).hom.continuous

lemma bouquetObj (J : Type u) (m : ℕ) : IsObject (bouquet J (m+1)) := by
  let X := (PUnit : Type u)
  let := pointCells.{u}.choose
  let a : J → C(P202.Cellular.Sphere (m+1),X) := fun _ => ContinuousMap.const _ .unit
  obtain ⟨W,_⟩ := JointTopology.HCWGlue.attach (TopCat.of X) J (m+1) a (by
    intro j y _
    obtain ⟨c,hc⟩ := pointCells.{u}.choose_spec.2
    simp only [skeletonLT,mem_iUnion]
    exact ⟨0,by omega,c,Subsingleton.elim PUnit.unit y ▸ hc⟩)
  let Z := P202.Attachments.Attached (fun _ : J => m+1) a
  let := W.cw
  obtain ⟨d,D,hd⟩ := skeletonPair (X := Z) (m+1) (m+2)
  obtain ⟨P⟩ := pieceExists _ _ D hd
  obtain ⟨e,h,_⟩ := wedgeHomeo (layerWedge (X := Z) (n := m+1) P)
  let k : Cell Z (m+1) ≃ J := (W.labels _).trans {
    toFun := Sum.elim (fun x => ((pointCells.choose_spec.1 _ (Nat.succ_ne_zero m)).false x).elim) Subtype.val
    invFun j := .inr ⟨j,rfl⟩
    left_inv := by
      rintro (x|⟨j,_⟩)
      · exact ((pointCells.choose_spec.1 _ (Nat.succ_ne_zero m)).false x).elim
      rfl
    right_inv _ := rfl }
  have w : IsObject (bouquet (Cell Z (m+1)) (m+1)) :=
    transferObj (X := P.obj.val) (Y := _) e.symm (e.symm_apply_eq.mpr h.symm) P.obj.property
  exact transferObj (X := bouquet (Cell Z (m+1)) (m+1)) (renameWedge k _) rfl w

abbrev sumCW (J : Type u) (n : ℕ) : CW.{u} := ⟨_,bouquetObj J n⟩
end

section
variable (T : Theory.{u}) (U : Homology.Theory.{u}) (n : ℤ) (A X : CW.{u})

lemma pullZero (x : T.H n X) : pull T n A X (.const _ _) x = 0 := by
  let a := BasedMap.const A.val oneSpace.{u}.val
  let b := BasedMap.const oneSpace.{u}.val X.val
  have h := T.composition n (X := A) (Y := oneSpace) (Z := X) a b
  refine (DFunLike.congr_fun h x).trans ?_
  have := T.reduced n oneSpace (inferInstanceAs (Subsingleton (PUnit : Type u)))
  exact (congrArg (pull T n A oneSpace a)
    (Subsingleton.elim (pull T n oneSpace X b x) 0)).trans (map_zero _)

lemma pushZero (x : U.H n A) : push U n A X (.const _ _) x = 0 := by
  let a := BasedMap.const A.val oneSpace.{u}.val
  let b := BasedMap.const oneSpace.{u}.val X.val
  have h := U.composition n (X := A) (Y := oneSpace) (Z := X) a b
  refine (DFunLike.congr_fun h x).trans ?_
  have := U.reduced n oneSpace (inferInstanceAs (Subsingleton (PUnit : Type u)))
  exact (congrArg (push U n oneSpace X b)
    (Subsingleton.elim (push U n A oneSpace a x) 0)).trans (map_zero _)

variable {A X} {Z : CW.{u}}

lemma pullComp (a : BasedMap A.val X.val) (b : BasedMap X.val Z.val) (x : T.H n Z) :
    pull T n A Z (b.comp a) x = pull T n A X a (pull T n X Z b x) :=
  DFunLike.congr_fun (T.composition n (X := A) (Y := X) (Z := Z) a b) x

lemma pushComp (a : BasedMap A.val X.val) (b : BasedMap X.val Z.val) (x : U.H n A) :
    push U n A Z (b.comp a) x = push U n X Z b (push U n A X a x) :=
  DFunLike.congr_fun (U.composition n (X := A) (Y := X) (Z := Z) a b) x

abbrev Two := ULift.{u} Bool
abbrev two (m : ℕ) : CW.{u} := sumCW Two m

def combine {m : ℕ} {Y : BasedSpace.{u}} (a b : BasedMap (sphere (m+1)) Y) :
    BasedMap (two m).val Y := wedgeDesc fun i : Two => if i.down then b else a

abbrev fstMap (m : ℕ) := combine (m := m) (.id (sphere.{u} (m+1))) (.const _ _)
abbrev sndMap (m : ℕ) := combine (m := m) (.const _ _) (.id (sphere.{u} (m+1)))
abbrev firstIn (m : ℕ) := insertSphere (m+1) (ULift.up false : Two.{u})
abbrev secondIn (m : ℕ) := insertSphere (m+1) (ULift.up true : Two.{u})

variable (m : ℕ)

lemma pullCombine (a b : BasedMap (sphere (m+1)) Z.val) (x : T.H n Z) :
    pull T n (two m) Z (combine a b) x =
      pull T n (two m) (sph (m+1)) (fstMap m) (pull T n (sph (m+1)) Z a x) +
      pull T n (two m) (sph (m+1)) (sndMap m) (pull T n (sph (m+1)) Z b x) := by
  apply (T.wedge n (fun _ : Two => sph (m+1)) (bouquetObj Two m)).1
  funext j
  change pull T n (sph (m+1)) (two m) (insertSphere (m+1) j) _ =
    pull T n (sph (m+1)) (two m) (insertSphere (m+1) j) _
  rw [map_add,← pullComp,← pullComp,← pullComp T n (X := two m)]
  rcases j with ⟨_|_⟩
  · change pull T n (sph (m+1)) Z a x =
      pull T n (sph (m+1)) (sph (m+1)) (.id _) _ +
      pull T n (sph (m+1)) (sph (m+1)) (.const _ _) _
    rw [pullZero,add_zero]
    exact (DFunLike.congr_fun (T.identity n (sph (m+1))) _).symm
  · change pull T n (sph (m+1)) Z b x =
      pull T n (sph (m+1)) (sph (m+1)) (.const _ _) _ +
      pull T n (sph (m+1)) (sph (m+1)) (.id _) _
    rw [pullZero,zero_add]
    exact (DFunLike.congr_fun (T.identity n (sph (m+1))) _).symm


lemma pushCombine (a b : BasedMap (sphere (m+1)) Z.val) (x : U.H n (two m)) :
    push U n (two m) Z (combine a b) x =
      push U n (sph (m+1)) Z a (push U n (two m) (sph (m+1)) (fstMap m) x) +
      push U n (sph (m+1)) Z b (push U n (two m) (sph (m+1)) (sndMap m) x) := by
  let F := fun _ : Two => sph.{u} (m+1)
  obtain ⟨w,rfl⟩ := (U.wedge n F (bouquetObj Two m)).2 x
  induction w using DirectSum.induction_on with
  | zero => simp only [map_zero,add_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,map_add,map_add,hx,hy,add_add_add_comm]
  | of j y =>
    have e : Homology.inclusions U.toGradedFunctor n F (bouquetObj Two m)
        (DirectSum.of _ j y) = push U n (sph (m+1)) (two m) (insertSphere (m+1) j) y :=
      DirectSum.toAddMonoid_of (fun i : Two => push U n (sph (m+1)) (two m) (insertSphere (m+1) i)) j y
    rw [e,← pushComp,← pushComp U n (X := two m),← pushComp U n (X := two m)]
    rcases j with ⟨_|_⟩
    · change push U n (sph (m+1)) Z a y = push U n (sph (m+1)) Z a
        (push U n (sph (m+1)) (sph (m+1)) (.id _) y) +
        push U n (sph (m+1)) Z b (push U n (sph (m+1)) (sph (m+1)) (.const _ _) y)
      rw [pushZero,map_zero,add_zero]
      exact congrArg _ (DFunLike.congr_fun (U.identity n (sph (m+1))) y).symm
    · change push U n (sph (m+1)) Z b y = push U n (sph (m+1)) Z a
        (push U n (sph (m+1)) (sph (m+1)) (.const _ _) y) +
        push U n (sph (m+1)) Z b (push U n (sph (m+1)) (sph (m+1)) (.id _) y)
      rw [pushZero,map_zero,zero_add]
      exact congrArg _ (DFunLike.congr_fun (U.identity n (sph (m+1))) y).symm

open CofiberSpec (cls Pinch)

def Splits {A Y : BasedSpace.{u}} (a b c : BasedMap (suspension A) Y) : Prop :=
  ∀ x (t : I),
    (∀ r : I, (r : ℝ) = 2 * t → c (suspMk A t x) = a (suspMk A r x)) ∧
    (∀ r : I, (r : ℝ) = 2 * t - 1 → c (suspMk A t x) = b (suspMk A r x))

lemma splitsUnique {A Y : BasedSpace.{u}} {a b c d : BasedMap (suspension A) Y}
    (h : Splits a b c) (k : Splits a b d) : c = d := by
  apply BasedMap.ext
  refine Cofiber.susInd A ?_
  intro t x
  obtain ⟨l,r⟩ := t.property
  by_cases e : (2:ℝ)*t ≤ 1
  · let z : I := ⟨2*t,by constructor <;> linarith⟩
    exact ((h x t).1 z rfl).trans ((k x t).1 z rfl).symm
  let z : I := ⟨2*t-1,by constructor <;> linarith⟩
  exact ((h x t).2 z rfl).trans ((k x t).2 z rfl).symm

lemma postSplits {A Y W : BasedSpace.{u}} {a b c : BasedMap (suspension A) Y}
    (h : Splits a b c) (e : BasedMap Y W) :
    Splits (e.comp a) (e.comp b) (e.comp c) :=
  fun x t => ⟨fun r hr => congrArg e ((h x t).1 r hr),fun r hr => congrArg e ((h x t).2 r hr)⟩

lemma pinchMap :
    ∃ d : BasedMap (suspension (sphere m)) (two.{u} m).val,
      Splits (firstIn m) (secondIn m) d ∧
      cls ((fstMap m).comp d) = cls (.id _) ∧ cls ((sndMap m).comp d) = cls (.id _) := by
  obtain ⟨_,_,h⟩ := Cofiber.pinchExists (sphere m) (two.{u} m).val (sphereObj m).1
  obtain ⟨d,_,hd⟩ := h (firstIn m) (secondIn m)
  obtain ⟨g,hg,w⟩ := Cofiber.pinchExists (sphere.{u} m) (sphere (m+1)) (sphereObj m).1
  let := g
  obtain ⟨c,hc,sc⟩ := w (.id _) (.const _ _)
  obtain ⟨b,hb,sb⟩ := w (.const _ _) (.id _)
  refine ⟨d,hd,?_,?_⟩
  · rw [splitsUnique (postSplits hd (fstMap m)) sc,hc,hg,mul_one]
    rfl
  · rw [splitsUnique (postSplits hd (sndMap m)) sb,hb,hg,one_mul]
    rfl

lemma pullSplits {a b c : BasedMap (suspension (sphere m)) Z.val}
    (h : Splits a b c) (x : T.H n Z) :
    pull T n (sph (m+1)) Z c x =
      pull T n (sph (m+1)) Z a x + pull T n (sph (m+1)) Z b x := by
  obtain ⟨d,hd,l,r⟩ := pinchMap.{u} m
  have e : c = (combine a b).comp d := splitsUnique h (postSplits hd (combine a b))
  erw [e,pullComp T n (X := two m),pullCombine T n (Z := Z),map_add,
    ← pullComp T n (X := two m),← pullComp T n (X := two m)]
  have left := T.homotopy n (X := sph (m+1)) (Y := sph (m+1)) _ _ (Cofiber.hom l)
  have right := T.homotopy n (X := sph (m+1)) (Y := sph (m+1)) _ _ (Cofiber.hom r)
  unfold pull
  erw [left,right,T.identity]
  rfl

lemma pushSplits {a b c : BasedMap (suspension (sphere m)) Z.val}
    (h : Splits a b c) (x : U.H n (sph (m+1))) :
    push U n (sph (m+1)) Z c x =
      push U n (sph (m+1)) Z a x + push U n (sph (m+1)) Z b x := by
  obtain ⟨d,hd,l,r⟩ := pinchMap.{u} m
  have e : c = (combine a b).comp d := splitsUnique h (postSplits hd (combine a b))
  erw [e,pushComp U n (X := two m),pushCombine U n (Z := Z),
    ← pushComp U n (X := two m),← pushComp U n (X := two m)]
  have left := U.homotopy n (X := sph (m+1)) (Y := sph (m+1)) _ _ (Cofiber.hom l)
  have right := U.homotopy n (X := sph (m+1)) (Y := sph (m+1)) _ _ (Cofiber.hom r)
  unfold push
  erw [left,right,U.identity]
  rfl
end

open private descend cubeOnto unitAt from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereDegree
open JointTopology.Homotopy.HDiskClass.Spec (H)
open CategoryTheory.Limits

abbrev EndSphere (m : ℕ) := BasedMap (sphere.{u} m) (sphere m)
abbrev cubeGroup (m : ℕ) := Additive (HomotopyGroup.Pi (m+2) (sphere.{u} (m+2)) (sphere (m+2)).point)
abbrev cubeClass (m : ℕ) (f : EndSphere.{u} (m+2)) : cubeGroup.{u} m :=
  Additive.ofMul (Quotient.mk' (mapLoop f (sphereIdentityLoop (m+2))))

lemma cubeSurj (m : ℕ) : Function.Surjective (cubeClass.{u} m) := by
  intro x
  obtain ⟨a,ha⟩ := Quotient.exists_rep x.toMul
  obtain ⟨g,hg⟩ := descend (m+2) (m+2) rfl (by omega) a
  refine ⟨g,?_⟩
  change Additive.ofMul (Quotient.mk' (mapLoop g (SphereDegreeSpec.identityCube _ _ rfl))) = _
  rw [hg]
  exact congrArg Additive.ofMul ha

lemma cubeHom {m : ℕ} {a b : EndSphere.{u} (m+2)}
    (e : cubeClass m a = cubeClass m b) :
    a.hom.HomotopicRel b.hom {(sphere (m+2)).point} := by
  let q := sphereIdentityLoop.{u} (m+2)
  obtain ⟨F⟩ := (show (mapLoop a q).val.HomotopicRel (mapLoop b q).val (Cube.boundary _) from
    Quotient.exact (congrArg Additive.toMul e))
  let := (sphereObj.{u} (m+2)).2.some.val.hausdorff
  have surj : Function.Surjective q.val := cubeOnto _ _ rfl (by omega)
  have hq := IsQuotientMap.of_surjective_continuous surj q.val.continuous
  choose r hr using surj
  have eq (v) : q (r (q v)) = q v := hr (q v)
  have endp (s v) (h : v ∈ Cube.boundary (Fin (m+2))) :
      F (s,v) = (sphere (m+2)).point :=
    (F.eq_fst s h).trans (GenLoop.boundary (mapLoop a q) v h)
  let G := fun z : I × sphere.{u} (m+2) => F (z.1,r z.2)
  have cont : Continuous G := by
    apply hq.continuous_lift_prod_right
    apply F.continuous.congr
    rintro ⟨s,v⟩
    rcases sphereIdentityLoop_fibers _ _ _ (eq v) with h|⟨h,k⟩
    · change F (s,v) = F (s,r (q v))
      rw [h]
    exact (endp s v k).trans (endp s _ h).symm
  refine ⟨{ toFun := G, continuous_toFun := cont, map_zero_left := ?_,
            map_one_left := ?_, prop' := ?_ }⟩
  · exact fun x => (F.apply_zero _).trans (congrArg a (hr x))
  · exact fun x => (F.apply_one _).trans (congrArg b (hr x))
  · rintro s _ (rfl : _ = (sphere (m+2)).point)
    exact (endp s _ (sphereIdentityLoop_eq_point _ _ (hr _))).trans a.point_eq.symm

lemma cubeAdd {m : ℕ} {a b c : EndSphere.{u} (m+2)}
    (h : Splits (A := sphere (m+1)) a b c) :
    cubeClass m c = cubeClass m b + cubeClass m a := by
  have eq : mapLoop c (sphereIdentityLoop (m+2)) =
      GenLoop.transAt (Fin.last (m+1)) (mapLoop a (sphereIdentityLoop (m+2)))
        (mapLoop b (sphereIdentityLoop (m+2))) := by
    apply GenLoop.ext
    intro v
    let i := Fin.last (m+1)
    let y := sphereIdentityLoop.{u} (m+1) (Fin.init v)
    have ev (r : I) :
        sphereIdentityLoop.{u} (m+2) (Function.update v i r) = suspMk _ r y := by
      change suspMk _ (Function.update v i r i)
        (sphereIdentityLoop (m+1) (Fin.init (Function.update v (Fin.last _) r))) = _
      rw [Function.update_self,Fin.init_update_last]
    change c (suspMk _ (v i) y) = if (v i : ℝ) ≤ 1/2 then
      a (sphereIdentityLoop (m+2) (Function.update v i (Set.projIcc 0 1 zero_le_one (2*v i))))
      else b (sphereIdentityLoop (m+2)
        (Function.update v i (Set.projIcc 0 1 zero_le_one (2*v i-1))))
    obtain ⟨l,r⟩ := (v i).property
    split_ifs with t
    · rw [ev,Set.projIcc_of_mem _ (show 2*(v i : ℝ) ∈ Set.Icc 0 1 from by constructor <;> linarith)]
      exact (h y (v i)).1 _ rfl
    · rw [ev,Set.projIcc_of_mem _ (show 2*(v i : ℝ)-1 ∈ Set.Icc 0 1 from by constructor <;> linarith)]
      exact (h y (v i)).2 _ rfl
  unfold cubeClass
  rw [eq]
  exact congrArg Additive.ofMul (HomotopyGroup.mul_spec (i := Fin.last (m+1))).symm

lemma normalizeStage (m l i : ℕ) (e : m = l+2) (k : l = i)
    (d : Additive (HomotopyGroup.Pi (l+2) (sphere.{u} m) (sphere m).point) ≃+ ℤ)
    (hd : d (Additive.ofMul (Quotient.mk' (SphereDegreeSpec.identityCube m (l+2) e))) = 1)
    (z : (H (l+2)).obj (sphere.{u} m).space ≃+ ℤ)
    (hz : ∀ f : EndSphere m, d (Additive.ofMul (Quotient.mk'
      (mapLoop f (SphereDegreeSpec.identityCube m (l+2) e)))) =
      z ((H (l+2)).map (TopCat.ofHom f.hom) (z.symm 1))) :
    ∃ (D : cubeGroup.{u} i ≃+ ℤ) (Z : (H (i+2)).obj (sphere.{u} (i+2)).space ≃+ ℤ),
      D (cubeClass i (.id _)) = 1 ∧ ∀ f, D (cubeClass i f) =
        Z ((H (i+2)).map (TopCat.ofHom f.hom) (Z.symm 1)) := by
  subst l m
  exact ⟨d,z,hd,hz⟩

open SphereDegreeSpec (k q D)
lemma normalizedDegree (i : ℕ) :
    ∃ (d : cubeGroup.{u} i ≃+ ℤ) (z : (H (i+2)).obj (sphere.{u} (i+2)).space ≃+ ℤ),
      d (cubeClass i (.id _)) = 1 ∧ ∀ f, d (cubeClass i f) =
        z ((H (i+2)).map (TopCat.ofHom f.hom) (z.symm 1)) := by
  obtain ⟨_,d,hd,w⟩ := sphereDegree.{u}
  obtain ⟨b,_,z,hz⟩ := w i
  let e := (AddEquiv.ofBijective (colimit.ι D.{u} i).hom b).trans d
  have he : e (Quotient.mk' (q i)) = 1 := (congrArg d (unitAt i)).trans hd
  exact normalizeStage (tailStart 0 + i) (k i) i
    (by simp [SphereDegreeSpec.k,tailStart,excessDegree,Nat.add_comm]) (by simp [SphereDegreeSpec.k,excessDegree]) e he z hz

section
variable {m : ℕ} {M : Type u} [AddCommGroup M]

lemma scalarAction (w : EndSphere.{u} (m+2) → M)
    (hom : ∀ a b, a.hom.HomotopicRel b.hom {(sphere (m+2)).point} → w a = w b)
    (add : ∀ a b c, Splits (A := sphere (m+1)) a b c → w c = w a + w b)
    (d : cubeGroup.{u} m ≃+ ℤ) (hd : d (cubeClass m (.id _)) = 1)
    (f : EndSphere.{u} (m+2)) : w f = d (cubeClass m f) • w (.id _) := by
  choose r hr using cubeSurj.{u} m
  have ev (a) : w (r (cubeClass m a)) = w a := hom _ _ (cubeHom (hr _))
  let φ : cubeGroup m →+ M := AddMonoidHom.mk' (fun v => w (r v)) (by
    intro x y
    obtain ⟨_,_,h⟩ := Cofiber.pinchExists (sphere.{u} (m+1)) (sphere (m+2)) (sphereObj _).1
    obtain ⟨c,_,hc⟩ := h (r y) (r x)
    have e := cubeAdd (m := m) (a := r y) (b := r x) (c := c) hc
    rw [hr,hr] at e
    exact (hom _ _ (cubeHom ((hr _).trans e.symm))).trans
      ((add _ _ c hc).trans (add_comm _ _)))
  have l : cubeClass m f = d (cubeClass m f) • cubeClass m (.id _) := by
    apply d.injective
    rw [map_zsmul,hd,zsmul_eq_mul,mul_one,Int.cast_id]
  calc
    w f = φ (cubeClass m f) := (ev f).symm
    _ = _ := by
      conv => lhs; rw [l,map_zsmul]
      exact congrArg (d (cubeClass m f) • ·) (ev _)

theorem sphereAction (m : ℕ) :
    ∃ z : (H (m+2)).obj (sphere.{u} (m+2)).space ≃+ ℤ, ∀ f : EndSphere.{u} (m+2),
    let a := z ((H (m+2)).map (TopCat.ofHom f.hom) (z.symm 1))
    (∀ (T : Theory.{u}) (n : ℤ) (x : T.H n (sph (m+2))),
      pull T n (sph (m+2)) (sph (m+2)) f x = a • x) ∧
    (∀ (U : Homology.Theory.{u}) (n : ℤ) (x : U.H n (sph (m+2))),
      push U n (sph (m+2)) (sph (m+2)) f x = a • x) := by
  obtain ⟨d,z,hd,hz⟩ := normalizedDegree.{u} m
  refine ⟨z,fun f => ?_⟩
  dsimp only
  rw [← hz]
  constructor
  · intro T n x
    have e := scalarAction (fun g => pull T n (sph (m+2)) (sph (m+2)) g x)
      (fun a b h => DFunLike.congr_fun (T.homotopy n (X := sph (m+2)) (Y := sph (m+2)) a b h) x)
      (fun _ _ _ h => pullSplits T n (Z := sph (m+2)) (m+1) h x) d hd f
    exact e.trans (congrArg (d (cubeClass m f) • ·) (DFunLike.congr_fun (T.identity n _) x))
  · intro U n x
    have e := scalarAction (fun g => push U n (sph (m+2)) (sph (m+2)) g x)
      (fun a b h => DFunLike.congr_fun (U.homotopy n (X := sph (m+2)) (Y := sph (m+2)) a b h) x)
      (fun _ _ _ h => pushSplits U n (Z := sph (m+2)) (m+1) h x) d hd f
    exact e.trans (congrArg (d (cubeClass m f) • ·) (DFunLike.congr_fun (U.identity n _) x))
end

/-- Stabilize twice so that degree uses the abelian tail even at vertices and edges. -/
def stableDegree (m : ℕ) (f : EndSphere.{u} m) : ℤ :=
  let z := (sphereAction.{u} m).choose
  z ((H (m+2)).map (TopCat.ofHom (suspMap (suspMap f)).hom) (z.symm 1))

lemma desuspendPull (T : Theory.{u}) (m : ℕ) (f : EndSphere.{u} m) (a : ℤ)
    (h : ∀ n (x : T.H n (sph (m+1))),
      pull T n (sph (m+1)) (sph (m+1)) (suspMap f) x = a • x)
    (n : ℤ) (x : T.H n (sph m)) :
    pull T n (sph m) (sph m) f x = a • x := by
  apply (T.shift n (sph m) (sphereObj (m+1))).injective
  unfold pull
  rw [T.natural n (X := sph m) (Y := sph m) f (sphereObj (m+1)) (sphereObj (m+1)),map_zsmul]
  exact h _ _

lemma desuspendPush (U : Homology.Theory.{u}) (m : ℕ) (f : EndSphere.{u} m) (a : ℤ)
    (h : ∀ n (x : U.H n (sph (m+1))),
      push U n (sph (m+1)) (sph (m+1)) (suspMap f) x = a • x)
    (n : ℤ) (x : U.H n (sph m)) :
    push U n (sph m) (sph m) f x = a • x := by
  apply (U.shift n (sph m) (sphereObj (m+1))).injective
  unfold push
  rw [U.natural n (X := sph m) (Y := sph m) f (sphereObj (m+1)) (sphereObj (m+1)),map_zsmul]
  exact h _ _

theorem pullDegree (T : Theory.{u}) (m : ℕ) (f : EndSphere.{u} m)
    (n : ℤ) (x : T.H n (sph m)) :
    pull T n (sph m) (sph m) f x = stableDegree m f • x :=
  desuspendPull T m f _ (desuspendPull T (m+1) (suspMap f) _
    (((sphereAction m).choose_spec (suspMap (suspMap f))).1 T)) n x

theorem pushDegree (U : Homology.Theory.{u}) (m : ℕ) (f : EndSphere.{u} m)
    (n : ℤ) (x : U.H n (sph m)) :
    push U n (sph m) (sph m) f x = stableDegree m f • x :=
  desuspendPush U m f _ (desuspendPush U (m+1) (suspMap f) _
    (((sphereAction m).choose_spec (suspMap (suspMap f))).2 U)) n x

section
variable {B F : FinCW.{u}} (G : Geometry B) (K : Geometry F)
  {s r : ℕ}

abbrev cellIn (i : Cell B.X s) :=
  (forward (A := wedgeCW B s G) (X := (G.L s).obj) (wedgeToLayer B s G)
    (wedgeBase B s G)).comp (insertSphere s i)

def cellOut (i : Cell B.X s) :=
  (wedgeDesc (n := s) (Z := sphere s) fun j : Cell B.X s => if j = i then .id _ else .const _ _).comp
    (backward (A := wedgeCW B s G) (X := (G.L s).obj) (wedgeToLayer B s G) (wedgeBase B s G))

lemma cellOutIn (i j : Cell B.X s) : (cellOut G i).comp (cellIn G j) =
    if j = i then .id _ else .const _ _ := by
  apply BasedMap.ext
  intro x
  let a : Cell B.X s → EndSphere.{u} s := fun k => if k = i then .id _ else .const _ _
  change wedgeDesc a ((wedgeToLayer B s G).symm (wedgeToLayer B s G (insertSphere s j x))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

abbrev cellEntry (g : BasedMap (G.L s).obj.val (K.L s).obj.val)
    (i : Cell B.X s) (j : Cell F.X s) : EndSphere.{u} s :=
  (cellOut K j).comp (g.comp (cellIn G i))

abbrev edgeEntry (i : Cell B.X (s+1)) (j : Cell B.X s) : EndSphere.{u} (s+1) :=
  (suspMap (cellOut G j)).comp ((edge G s).comp
    (show BasedMap (sphere (s+1)) (G.L ((s:ℤ)+1)).obj.val from cellIn G i))

lemma coEntry (T : Theory.{u}) (n : ℤ) (g : BasedMap (G.L s).obj.val (K.L s).obj.val)
    (i : Cell B.X s) (j : Cell F.X s) (x : T.H n (sph s)) :
    pull T n (sph s) (G.L s).obj (cellIn G i)
      (pull T n (G.L s).obj (K.L s).obj g (pull T n (K.L s).obj (sph s) (cellOut K j) x)) =
    stableDegree s (cellEntry G K g i j) • x := by
  rw [← pullComp,← pullComp]
  exact pullDegree T s _ n x

lemma hoEntry (U : Homology.Theory.{u}) (n : ℤ) (g : BasedMap (G.L s).obj.val (K.L s).obj.val)
    (i : Cell B.X s) (j : Cell F.X s) (x : U.H n (sph s)) :
    push U n (K.L s).obj (sph s) (cellOut K j)
      (push U n (G.L s).obj (K.L s).obj g (push U n (sph s) (G.L s).obj (cellIn G i) x)) =
    stableDegree s (cellEntry G K g i j) • x := by
  rw [← pushComp,← pushComp]
  exact pushDegree U s _ n x

set_option maxHeartbeats 1200000 in
lemma coEdgeEntry (T : Theory.{u}) (n : ℤ) (i : Cell B.X (s+1)) (j : Cell B.X s)
    (x : T.H n (sph s)) :
    pull T (n+1) (sph (s+1)) (G.L ((s+1 : ℕ) : ℤ)).obj (cellIn G i)
      ((coDiagram G T).j (s+1) (n+1) ((coDiagram G T).k s n
        (pull T n (G.L s).obj (sph s) (cellOut G j) x))) =
    stableDegree (s+1) (edgeEntry G i j) • T.shift n (sph s) (sphereObj (s+1)) x := by
  rw [coFirst]
  have h := T.natural n (X := (G.L s).obj) (Y := sph s) (cellOut G j)
    (G.co s).sus (sphereObj (s+1)) x
  unfold pull at *
  erw [h]
  exact (show _ from by
    have w := pullDegree T (s+1) (edgeEntry G i j) (n+1)
      (T.shift n (sph s) (sphereObj (s+1)) x)
    unfold edgeEntry pull at w
    erw [T.composition _ (X := sph (s+1)) (Y := Susp (G.L s).obj (G.co s).sus)
      (Z := sph (s+1)) _ _, AddMonoidHom.comp_apply,
      T.composition _ (X := sph (s+1)) (Y := (G.L ((s+1 : ℕ) : ℤ)).obj)
        (Z := Susp (G.L s).obj (G.co s).sus) _ _,AddMonoidHom.comp_apply] at w
    exact w)

abbrev edgePush (U : Homology.Theory.{u}) (p n : ℤ) :=
  (U.shift n (G.L p).obj (G.co p).sus).symm.toAddMonoidHom.comp
    (push U (n+1) (G.L (p+1)).obj (Susp (G.L p).obj (G.co p).sus) (edge G p))

lemma hoFirst (U : Homology.Theory.{u}) (p n : ℤ) :
    HEq ((hoDiagram G U).j (p+1) (n+1) |>.comp ((hoDiagram G U).k p n))
      (edgePush G U (-(p+1)) (-(n+1))) := by
  obtain ⟨a,e,h⟩ := sameEdge G p
  let m := -(n+1)
  let q := -(p+1)
  have aux (r l : ℤ) (hr : r = q+1) (hl : l = m+1)
      (c : BasedMap (G.L r).obj.val (suspension (G.L q).obj.val))
      (hc : HEq c (edge G q))
      (k : U.H l (G.L r).obj →+ U.H m (G.L q).obj)
      (hk : ∀ x, U.shift m (G.L q).obj (G.co q).sus (k x) =
        push U (m+1) (G.L r).obj (Susp (G.L q).obj (G.co q).sus) c (hl ▸ x)) :
      HEq k (edgePush G U q m) := by
    subst r l
    have he := eq_of_heq hc
    subst c
    apply heq_of_eq
    ext x
    exact (U.shift m (G.L q).obj (G.co q).sus).eq_symm_apply.mpr (hk x)
  refine aux (-p) (-n) (by unfold q; omega) (by unfold m; omega) a e _ ?_
  intro x
  have w := U.homotopy (m+1) (X := (G.L (-p)).obj)
    (Y := Susp (G.L q).obj (G.co q).sus) a (dualEdge G p) h
  unfold push
  rw [w]
  exact hoFirstAux G U p (-n) m (by unfold m; omega) x

set_option maxHeartbeats 1200000 in
lemma hoEdgeEntry (U : Homology.Theory.{u}) (n : ℤ) (i : Cell B.X (s+1)) (j : Cell B.X s)
    (x : U.H (n+1) (sph (s+1))) :
    U.shift n (sph s) (sphereObj (s+1))
      (push U n (G.L s).obj (sph s) (cellOut G j)
        (edgePush G U s n (push U (n+1) (sph (s+1)) (G.L ((s+1 : ℕ) : ℤ)).obj (cellIn G i) x))) =
    stableDegree (s+1) (edgeEntry G i j) • x := by
  unfold push
  erw [U.natural n (X := (G.L s).obj) (Y := sph s) (cellOut G j)
    (G.co s).sus (sphereObj (s+1))]
  have w := pushDegree U (s+1) (edgeEntry G i j) (n+1) x
  unfold edgeEntry push at w
  erw [U.composition _ (X := sph (s+1)) (Y := Susp (G.L s).obj (G.co s).sus)
    (Z := sph (s+1)) _ _, AddMonoidHom.comp_apply,
    U.composition _ (X := sph (s+1)) (Y := (G.L ((s+1 : ℕ) : ℤ)).obj)
      (Z := Susp (G.L s).obj (G.co s).sus) _ _,AddMonoidHom.comp_apply] at w
  refine Eq.trans ?_ w
  exact congrArg (push U (n+1) (Susp (G.L s).obj (G.co s).sus)
    (sph (s+1)) (suspMap (cellOut G j)))
    ((U.shift n (G.L s).obj (G.co s).sus).apply_symm_apply _)
end

section
variable {B : FinCW.{u}} {s : ℕ} (G : Geometry B) (T : Theory.{u}) (U : Homology.Theory.{u})
  {n t : ℤ}

abbrev basisCell (B : FinCW.{u}) {s : ℕ} (i : Cell B.X s) :=
  (coordinates B s).symm (Finsupp.single i 1)

lemma coEval (a : T.H t star ≃+ T.H n (sph s)) (x : T.H n (G.L s).obj) (i : Cell B.X s) :
    (show (Chains.cellularIntegral B.X).X s →ₗ[ℤ] T.H t star from coLayer B s G T n t a x) (basisCell B i) =
      a.symm (pull T n (sph s) (G.L s).obj (cellIn G i) x) := by
  let w := forward (A := wedgeCW B s G) (X := (G.L s).obj) (wedgeToLayer B s G) (wedgeBase B s G)
  let z := fun j : Cell B.X s => a.symm (pull T n (sph s) (wedgeCW B s G) (insertSphere s j)
    (pull T n (wedgeCW B s G) (G.L s).obj w x))
  change Finsupp.llift (T.H t star) ℤ ℤ _ z ((coordinates B s) (basisCell B i)) = _
  unfold basisCell cellIn
  rw [LinearEquiv.apply_symm_apply,pullComp T n (X := wedgeCW B s G)]
  exact congrFun ((Finsupp.llift (T.H t star) ℤ ℤ _).symm_apply_apply z) i

lemma hoEval (a : U.H t star ≃+ U.H n (sph s)) (x : U.H n (G.L s).obj) (i : Cell B.X s) :
    hoCoordinates B s (U.H t star) (hoLayer B s G U n t a x) i =
      a.symm (push U n (G.L s).obj (sph s) (cellOut G i) x) := by
  let w := forward (A := wedgeCW B s G) (X := (G.L s).obj) (wedgeToLayer B s G) (wedgeBase B s G)
  let F := fun _ : Cell B.X s => sph.{u} s
  let W := wedgeObj B s G
  let h := hoHomeo U n (A := wedgeCW B s G) (X := (G.L s).obj)
    (wedgeToLayer B s G) (wedgeBase B s G)
  let e := AddEquiv.ofBijective (Homology.inclusions U.toGradedFunctor n F W) (U.wedge n F W)
  let d := finsuppLEquivDirectSum ℤ (U.H n (sph s)) (Cell B.X s)
  let c := hoCoordinates B s (U.H t star)
  change c (c.symm (Finsupp.mapRange.addEquiv a.symm (d.symm (e.symm (h.symm x))))) i = _
  rw [AddEquiv.apply_symm_apply]
  apply congrArg a.symm
  obtain ⟨v,rfl⟩ := h.surjective x
  obtain ⟨y,rfl⟩ := e.surjective v
  rw [h.symm_apply_apply,e.symm_apply_apply]
  induction y using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
  | of j y =>
    have ed : d.symm (DirectSum.of _ j y) = Finsupp.single j y :=
      d.symm_apply_eq.mpr (finsuppLEquivDirectSum_single _ _ _ _ _).symm
    have ee : e (DirectSum.of _ j y) =
        push U n (sph s) (wedgeCW B s G) (insertSphere s j) y :=
      DirectSum.toAddMonoid_of (fun l => push U n (sph s) (wedgeCW B s G) (insertSphere s l)) j y
    rw [ed,ee]
    change _ = push U n (G.L s).obj (sph s) (cellOut G i)
      (push U n (wedgeCW B s G) (G.L s).obj w _)
    rw [← pushComp U n (X := wedgeCW B s G),← pushComp]
    change _ = push U n (sph s) (sph s) ((cellOut G i).comp (cellIn G j)) _
    rw [cellOutIn]
    split_ifs with he
    · subst j
      rw [Finsupp.single_eq_same]
      exact (DFunLike.congr_fun (U.identity n _) y).symm
    rw [pushZero,Finsupp.single_eq_of_ne (Ne.symm he)]

lemma hoPure (A : Type u) [AddCommGroup A] (x : (Chains.cellularIntegral B.X).X s)
    (y : A) (i : Cell B.X s) :
    hoCoordinates B s A (x ⊗ₜ[ℤ] y) i = coordinates B s x i • y :=
  TensorProduct.finsuppScalarLeft_apply_tmul_apply _ _ _

lemma hoBasis (a : U.H t star ≃+ U.H n (sph s)) (i : Cell B.X s) (y : U.H t star) :
    hoLayer B s G U n t a (push U n (sph s) (G.L s).obj (cellIn G i) (a y)) =
      basisCell B i ⊗ₜ[ℤ] y := by
  apply (hoCoordinates B s (U.H t star)).injective
  ext j
  rw [hoEval,hoPure,basisCell,LinearEquiv.apply_symm_apply,← pushComp,cellOutIn]
  split_ifs with h
  · subst j
    rw [Finsupp.single_eq_same,one_smul]
    exact (congrArg a.symm (DFunLike.congr_fun (U.identity n _) _)).trans (a.symm_apply_apply _)
  rw [pushZero,map_zero,Finsupp.single_eq_of_ne (Ne.symm h),zero_smul]

lemma coBasis (a : T.H t star ≃+ T.H n (sph s)) (i : Cell B.X s) (y : T.H t star)
    (z : (Chains.cellularIntegral B.X).X s) :
    (show (Chains.cellularIntegral B.X).X s →ₗ[ℤ] T.H t star from coLayer B s G T n t a
      (pull T n (G.L s).obj (sph s) (cellOut G i) (a y))) z =
      coordinates B s z i • y := by
  let l : (Chains.cellularIntegral B.X).X s →ₗ[ℤ] T.H t star :=
    coLayer B s G T n t a (pull T n (G.L s).obj (sph s) (cellOut G i) (a y))
  obtain ⟨w,rfl⟩ := (coordinates B s).symm.surjective z
  change l _ = _
  rw [LinearEquiv.apply_symm_apply]
  induction w using Finsupp.induction with
  | zero => simp
  | @single_add j r w _ _ ih =>
    rw [map_add,map_add,Finsupp.add_apply,add_smul,ih]
    congr 1
    have e : Finsupp.single j r = r • (Finsupp.single j 1 : Cell B.X s →₀ ℤ) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [e,map_zsmul,map_zsmul,Finsupp.smul_apply,smul_assoc]
    apply congrArg (r • ·)
    have ev := coEval G T a (pull T n (G.L s).obj (sph s) (cellOut G i) (a y)) j
    rw [← pullComp,cellOutIn] at ev
    refine ev.trans ?_
    split_ifs with h
    · subst j
      rw [Finsupp.single_eq_same,one_smul]
      exact (congrArg a.symm (DFunLike.congr_fun (T.identity n _) _)).trans (a.symm_apply_apply _)
    rw [pullZero,map_zero,Finsupp.single_eq_of_ne (Ne.symm h),zero_smul]

lemma coExt {A : Type u} [AddCommGroup A]
    (f g : (Chains.cellularIntegral B.X).X s →ₗ[ℤ] A)
    (e : ∀ i, f (basisCell B i) = g (basisCell B i)) : f = g := by
  have h : f.comp (coordinates B s).symm.toLinearMap =
      g.comp (coordinates B s).symm.toLinearMap := by
    apply (Finsupp.llift A ℤ ℤ _).symm.injective
    exact funext e
  ext x
  obtain ⟨z,rfl⟩ := (coordinates B s).symm.surjective x
  exact DFunLike.congr_fun h z

lemma testCo (a : T.H t star ≃+ T.H n (sph s))
    {M : Type u} [AddCommGroup M] (l r : T.H n (G.L s).obj →+ M)
    (h : ∀ i y, l (pull T n (G.L s).obj (sph s) (cellOut G i) (a y)) =
      r (pull T n (G.L s).obj (sph s) (cellOut G i) (a y))) (x : T.H n (G.L s).obj) :
    l x = r x := by
  let := B.fin
  let : Finite (Cell B.X s) := Finite.of_injective (fun c => (⟨s,c⟩ : Σ j, Cell B.X j))
    (fun _ _ e => by cases e; rfl)
  let := Fintype.ofFinite (Cell B.X s)
  let y := fun j => a.symm (pull T n (sph s) (G.L s).obj (cellIn G j) x)
  let v := fun i => pull T n (G.L s).obj (sph s) (cellOut G i) (a (y i))
  have ex : x = ∑ i, v i := by
    apply (coLayer B s G T n t a).injective
    apply coExt (B := B) (s := s)
    intro i
    rw [coEval,coEval,map_sum,Finset.sum_eq_single i]
    · unfold v
      rw [← pullComp,cellOutIn,ite_eq_left rfl]
      exact congrArg a.symm ((a.apply_symm_apply _).symm.trans
        (DFunLike.congr_fun (T.identity n _) _).symm)
    · intro j _ hj
      unfold v
      rw [← pullComp,cellOutIn,ite_eq_right (Ne.symm hj),pullZero]
    · simp
  rw [ex,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => h i (y i)

lemma testHo (a : U.H t star ≃+ U.H n (sph s))
    {M : Type u} [AddCommGroup M] (l r : U.H n (G.L s).obj →+ M)
    (h : ∀ i y, l (push U n (sph s) (G.L s).obj (cellIn G i) (a y)) =
      r (push U n (sph s) (G.L s).obj (cellIn G i) (a y))) (x : U.H n (G.L s).obj) :
    l x = r x := by
  let F := fun _ : Cell B.X s => sph.{u} s
  let W := wedgeObj B s G
  let d := hoHomeo U n (A := wedgeCW B s G) (X := (G.L s).obj)
    (wedgeToLayer B s G) (wedgeBase B s G)
  let e := Homology.inclusions U.toGradedFunctor n F W
  obtain ⟨y,rfl⟩ := d.surjective x
  obtain ⟨z,rfl⟩ := (U.wedge n F W).2 y
  change l (d (e z)) = r (d (e z))
  induction z using DirectSum.induction_on with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | of j y =>
    have ee : e (DirectSum.of _ j y) =
        push U n (sph s) (wedgeCW B s G) (insertSphere s j) y :=
      DirectSum.toAddMonoid_of (fun t => push U n (sph s) (wedgeCW B s G) (insertSphere s t)) j y
    have eq : d (e (DirectSum.of _ j y)) = push U n (sph s) (G.L s).obj (cellIn G j) y := by
      rw [ee,cellIn,pushComp U n (X := wedgeCW B s G)]
      rfl
    rw [eq]
    obtain ⟨v,rfl⟩ := a.surjective y
    exact h _ _
end

section
variable {B F : FinCW.{u}} (G : Geometry B) (K : Geometry F)
  {s r : ℕ} (T : Theory.{u}) (U : Homology.Theory.{u}) {n l t : ℤ}

abbrev term (B : FinCW.{u}) (p : ℤ) := (Chains.cellularIntegral B.X).X p
abbrev entry (M : term B s →ₗ[ℤ] term F r) (i : Cell B.X s) (j : Cell F.X r) :=
  coordinates F r (M (basisCell B i)) j

lemma coMatrix (a : T.H t star ≃+ T.H n (sph s)) (b : T.H t star ≃+ T.H l (sph r))
    (M : term B s →ₗ[ℤ] term F r) (D : T.H l (K.L r).obj →+ T.H n (G.L s).obj)
    (h : ∀ i j y, pull T n (sph s) (G.L s).obj (cellIn G i)
        (D (pull T l (K.L r).obj (sph r) (cellOut K j) (b y))) = entry M i j • a y)
    (x : T.H l (K.L r).obj) :
    coLayer B s G T n t a (D x) =
      (show term F r →ₗ[ℤ] T.H t star from coLayer F r K T l t b x).comp M := by
  let left := (coLayer B s G T n t a).toAddMonoidHom.comp D
  let right : T.H l (K.L r).obj →+ (CC star T B t).X s :=
    (((M.lcomp ℤ (T.H t star)).toAddMonoidHom).comp
      (coLayer F r K T l t b).toAddMonoidHom)
  refine testCo K T b left right ?_ x
  intro j y
  apply coExt (B := B) (s := s)
  intro i
  change (show term B s →ₗ[ℤ] T.H t star from coLayer B s G T n t a
    (D (pull T l (K.L r).obj (sph r) (cellOut K j) (b y)))) (basisCell B i) =
    (show term F r →ₗ[ℤ] T.H t star from coLayer F r K T l t b
      (pull T l (K.L r).obj (sph r) (cellOut K j) (b y))) (M (basisCell B i))
  rw [coEval,h,map_zsmul,AddEquiv.symm_apply_apply,coBasis]

lemma hoMatrix (a : U.H t star ≃+ U.H n (sph s)) (b : U.H t star ≃+ U.H l (sph r))
    (M : term B s →ₗ[ℤ] term F r) (D : U.H n (G.L s).obj →+ U.H l (K.L r).obj)
    (h : ∀ i j y, push U l (K.L r).obj (sph r) (cellOut K j)
        (D (push U n (sph s) (G.L s).obj (cellIn G i) (a y))) = entry M i j • b y)
    (x : U.H n (G.L s).obj) :
    hoLayer F r K U l t b (D x) = M.rTensor (U.H t star) (hoLayer B s G U n t a x) := by
  let left := (hoLayer F r K U l t b).toAddMonoidHom.comp D
  let right := (M.rTensor (U.H t star)).toAddMonoidHom.comp (hoLayer B s G U n t a).toAddMonoidHom
  refine testHo G U a left right ?_ x
  intro i y
  apply (hoCoordinates F r (U.H t star)).injective
  ext j
  change hoCoordinates F r _ (hoLayer F r K U l t b
    (D (push U n (sph s) (G.L s).obj (cellIn G i) (a y)))) j =
    hoCoordinates F r _ (M.rTensor (U.H t star) (hoLayer B s G U n t a
      (push U n (sph s) (G.L s).obj (cellIn G i) (a y)))) j
  rw [hoEval,h,map_zsmul,AddEquiv.symm_apply_apply,hoBasis,LinearMap.rTensor_tmul,hoPure]

abbrev cellularM (f : CellularMap B.X F.X) (p : ℤ) : term B p →ₗ[ℤ] term F p :=
  ((cellMap (B := B) (F := F) f).f p).hom

abbrev boundaryM (B : FinCW.{u}) (p : ℤ) : term B (p+1) →ₗ[ℤ] term B p :=
  ((Chains.cellularIntegral B.X).d (p+1) p).hom

def MapDegrees (G : Geometry B) (K : Geometry F) {f : CellularMap B.X F.X}
    (m : Induced G K f) : Prop :=
  ∀ (s : ℕ) (i : Cell B.X s) (j : Cell F.X s),
    stableDegree s (cellEntry G K (m.l s) i j) = entry (cellularM (B := B) (F := F) f s) i j

def BoundaryDegrees (G : Geometry B) (ε : ℕ → ℤˣ) : Prop :=
  ∀ (s : ℕ) (i : Cell B.X (s+1)) (j : Cell B.X s),
    stableDegree (s+1) (edgeEntry G i j) * (ε s : ℤ) =
      entry (boundaryM B s) i j * (ε (s+1) : ℤ)
end

section
variable {B F : FinCW.{u}} (G : Geometry B) (K : Geometry F) (ε : ℕ → ℤˣ)
  (T : Theory.{u}) (U : Homology.Theory.{u})

def twist (a : ℤˣ) (M : Type u) [AddCommGroup M] : M ≃+ M where
  toFun x := (a : ℤ) • x
  invFun x := (a : ℤ) • x
  left_inv x := by rcases Int.units_eq_one_or a with rfl|rfl <;> simp
  right_inv x := by rcases Int.units_eq_one_or a with rfl|rfl <;> simp
  map_add' _ _ := smul_add _ _ _

lemma twist_apply (a : ℤˣ) {M : Type u} [AddCommGroup M] (x : M) : twist a M x = (a : ℤ) • x := rfl

abbrev cs (s : ℕ) (n t : ℤ) (h : n = s+t) :=
  (coShift T t s n h).trans (twist (ε s) _)
abbrev hs (s : ℕ) (n t : ℤ) (h : n = s+t) :=
  (hoShift U t s n h).trans (twist (ε s) _)

lemma swapSign (a b : ℤˣ) (d k : ℤ) (h : d * (a : ℤ) = k * (b : ℤ)) :
    d * (b : ℤ) = k * (a : ℤ) := by
  rcases Int.units_eq_one_or a with rfl|rfl <;> rcases Int.units_eq_one_or b with rfl|rfl <;>
    simp at * <;> omega

lemma csSucc (s : ℕ) (n t : ℤ) (h : n = s+t) (y : T.H t star) :
    coShift T t (s+1) (n+1) (by omega) y =
      T.shift n (sph s) (sphereObj (s+1)) (coShift T t s n h y) := by
  subst n
  rw [coShift]
  rfl

lemma hsSucc (s : ℕ) (n t : ℤ) (h : n = s+t) (y : U.H t star) :
    hoShift U t (s+1) (n+1) (by omega) y =
      U.shift n (sph s) (sphereObj (s+1)) (hoShift U t s n h y) := by
  subst n
  rw [hoShift]
  rfl

lemma coBoundaryPos (hd : BoundaryDegrees G ε) (s : ℕ) (n t : ℤ) (h : n = s+t)
    (x : T.H n (G.L s).obj) :
    coLayer B (s+1) G T (n+1) t (cs ε T (s+1) (n+1) t (by omega))
      ((coDiagram G T).j (s+1) (n+1) ((coDiagram G T).k s n x)) =
      (CC star T B t).d s (s+1) (coLayer B s G T n t (cs ε T s n t h) x) := by
  refine coMatrix G G T (cs ε T (s+1) (n+1) t (by omega)) (cs ε T s n t h)
    (boundaryM B s) (((coDiagram G T).j (s+1) (n+1)).comp ((coDiagram G T).k s n)) ?_ x
  intro i j y
  erw [AddMonoidHom.comp_apply,coEdgeEntry]
  simp only [cs,AddEquiv.trans_apply,twist_apply]
  rw [map_zsmul,← mul_smul,hd, mul_smul,csSucc T s n t h]
  rfl

lemma hoBoundaryPos (hd : BoundaryDegrees G ε) (s : ℕ) (n t : ℤ) (h : n = s+t)
    (x : U.H (n+1) (G.L ((s+1 : ℕ) : ℤ)).obj) :
    hoLayer B s G U n t (hs ε U s n t h) (edgePush G U s n x) =
      (HC star U B t).d (s+1) s (hoLayer B (s+1) G U (n+1) t
        (hs ε U (s+1) (n+1) t (by omega)) x) := by
  refine hoMatrix G G U (hs ε U (s+1) (n+1) t (by omega)) (hs ε U s n t h)
    (boundaryM B s) (edgePush G U s n) ?_ x
  intro i j y
  apply (U.shift n (sph s) (sphereObj (s+1))).injective
  rw [hoEdgeEntry]
  simp only [hs,AddEquiv.trans_apply,twist_apply]
  rw [← mul_smul,swapSign _ _ _ _ (hd s i j),mul_smul,map_zsmul,map_zsmul,hsSucc U s n t h]
  rfl
end

section
variable {B F : FinCW.{u}} {s r : ℕ}

/-- Removing the extension by zero recovers the map on the skeletal pair groups. -/
private lemma extensionEntry (M : term B s ⟶ term F r)
    (φ : chainGroup B.X ℤ ℤ s ⟶ chainGroup F.X ℤ ℤ r)
    (e : M = (cellIso B s).hom ≫ φ ≫ (cellIso F r).inv) (i : Cell B.X s) (j : Cell F.X r) :
    entry M.hom i j = Chains.cellCoordinates F.X r
      (φ ((Chains.cellCoordinates B.X s).symm (Finsupp.single i 1))) j := by
  subst M
  let x := (Chains.cellCoordinates B.X s).symm (Finsupp.single i 1)
  let a := (cellIso B s).toLinearEquiv
  let b := (cellIso F r).toLinearEquiv
  change Chains.cellCoordinates F.X r (b (b.symm (φ (a (a.symm x))))) j = _
  erw [b.apply_symm_apply,a.apply_symm_apply]

lemma cellularEntry (f : CellularMap B.X F.X) (i : Cell B.X s) (j : Cell F.X s) :
    entry (cellularM (B := B) (F := F) f s) i j = Chains.cellCoordinates F.X s
      (cellularDegreeMap ℤ ℤ f s ((Chains.cellCoordinates B.X s).symm (Finsupp.single i 1))) j :=
  extensionEntry (B := B) (F := F) ((cellMap (B := B) (F := F) f).f s)
    (cellularDegreeMap ℤ ℤ f s)
    (HomologicalComplex.extendMap_f (cellularChainMap ℤ ℤ f) (degreeEmbedding 0)
      (i := s) (show (0 : ℤ) + s = s from zero_add _)) i j

lemma incidenceEntry (i : Cell B.X (s+1)) (j : Cell B.X s) :
    entry (boundaryM B s) i j = Chains.incidenceDegree B.X s i j := by
  refine extensionEntry (B := B) (F := B) ((Chains.cellularIntegral B.X).d (↑(s+1 : ℕ)) s)
    (differential B.X ℤ ℤ s) ?_ i j
  have h : (cellularComplex B.X ℤ ℤ).d (s+1) s = differential B.X ℤ ℤ s := by
    simp only [cellularComplex,ChainComplex.of_d]
  rw [← h]
  exact HomologicalComplex.extend_d_eq (cellularComplex B.X ℤ ℤ) (degreeEmbedding 0)
    (i := s+1) (j := s) (show (0 : ℤ) + ↑(s+1 : ℕ) = ↑(s+1 : ℕ) from zero_add _)
    (show (0 : ℤ) + s = s from zero_add _)

end

open private Rcomp from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IncidenceGenerators
open IncidenceIntegral (Rmap layerPair)

section
variable {B F : FinCW.{u}} (G : Geometry B) (K : Geometry F) {s : ℕ}

lemma cellInDisk (i : Cell B.X s) (z : Disk s) :
    cellIn G i (diskSphere s z) = (layerPair G s).map ((characteristicPairMap s i).map ⟨z⟩) :=
  wedgeDisk B s G i z

lemma projectSame (j : Cell B.X s) (z : sphere.{u} s) : cellOut G j (cellIn G j z) = z := by
  have h := cellOutIn G j j
  rw [ite_eq_left rfl] at h
  exact congrArg (fun f : EndSphere.{u} s => f z) h

lemma projectOther (j i : Cell B.X s) (h : i ≠ j) (z : sphere.{u} s) :
    cellOut G j (cellIn G i z) = (sphere s).point := by
  have w := cellOutIn G j i
  rw [ite_eq_right h] at w
  exact congrArg (fun f : EndSphere.{u} s => f z) w

/-- The inclusion, map of layers and projection act on the integral sphere
generator by exactly the coefficient of the given map of cellular chains. -/
theorem mapDegrees {f : CellularMap B.X F.X} (m : Induced G K f) : MapDegrees G K m := by
  obtain ⟨D⟩ := IncidenceIntegral.layerComparison.{u}
  intro n i j
  rw [cellularEntry (B := B) (F := F) f i j]
  have h : Rmap n ((cellOut K j).comp ((m.l n).comp (cellIn G i))) (D.gen n 1) =
      stableDegree n (cellEntry G K (m.l n) i j) • D.gen n 1 :=
    IncidenceIntegral.sphereDegree n _ (sphereAction n).choose _
  rw [← Rcomp,← Rcomp,← D.inclusion G n i (cellIn G i) (cellInDisk G i),
      ← D.natural m n,D.projection K n (cellIn K) j (cellOut K j)
        (cellInDisk K) (projectSame K j) (projectOther K j)] at h
  have w := congrArg (D.gen n).symm h.symm
  rw [map_zsmul,AddEquiv.symm_apply_apply,zsmul_eq_mul,Int.cast_id,mul_one,
    AddEquiv.symm_apply_apply] at w
  exact w

lemma representsEdge (s : ℕ) : IncidenceIntegral.RepresentsEdge G s (edge G s) := by
  let p := -(↑(s+1 : ℕ) : ℤ)
  obtain ⟨a,h,w⟩ := sameEdge G p
  refine ⟨a,h.trans ?_,w⟩
  rw [show -(p+1) = s by dsimp [p]; omega]

/-- The signs arise from the comparison between successive integral disk
orientations and suspension. They work for all spaces and both theories. -/
theorem coherentSigns :
    ∃ ε : ℕ → ℤˣ, ∀ {B : FinCW.{u}} (G : Geometry B), BoundaryDegrees G ε := by
  obtain ⟨ε,h⟩ := IncidenceIntegral.boundaryDegrees.{u}
  refine ⟨ε,?_⟩
  intro B G s i j
  rw [incidenceEntry (B := B) i j]
  exact h G s (edge G s) (representsEdge G s) i j (cellIn G i) (cellIn G) (cellOut G j)
    (cellInDisk G i) (cellInDisk G) (projectSame G j) (projectOther G j)
    (sphereAction (s+1)).choose
end

section
variable {B F : FinCW.{u}} (G : Geometry B) (K : Geometry F) (ε : ℕ → ℤˣ)
  (T : Theory.{u}) (U : Homology.Theory.{u})

private lemma negCo (B : FinCW.{u}) (p t : ℤ) (hp : p < 0) :
    Subsingleton ((CC star T B t).X p) := by
  let := negCells B p hp
  exact inferInstanceAs (Subsingleton (term B p →ₗ[ℤ] T.H t star))

private lemma negHo (B : FinCW.{u}) (p t : ℤ) (hp : p < 0) :
    Subsingleton ((HC star U B t).X p) := by
  let := negCells B p hp
  exact inferInstanceAs (Subsingleton (term B p ⊗[ℤ] U.H t star))

/-- In each nonnegative column use the same orientation correction on every cell. -/
def coColumn (p n t : ℤ) (h : n = p+t) :
    T.H n (G.L p).obj ≃+ (CC star T B t).X p := by
  cases p with
  | ofNat s => exact coLayer B s G T n t (cs ε T s n t h)
  | negSucc k =>
    letI := T.reduced n _ (negLayer G (.negSucc k) (by omega))
    letI := negCo T B (.negSucc k) t (by omega)
    exact trivialIso _ _

def hoColumn (p n t : ℤ) (h : n = p+t) :
    U.H n (G.L p).obj ≃+ (HC star U B t).X p := by
  cases p with
  | ofNat s => exact hoLayer B s G U n t (hs ε U s n t h)
  | negSucc k =>
    letI := U.reduced n _ (negLayer G (.negSucc k) (by omega))
    letI := negHo U B (.negSucc k) t (by omega)
    exact trivialIso _ _

lemma coBoundary (hd : BoundaryDegrees G ε) (p n t : ℤ) (h : n = p+t)
    (x : T.H n (G.L p).obj) :
    coColumn G ε T (p+1) (n+1) t (by omega)
        ((coDiagram G T).j (p+1) (n+1) ((coDiagram G T).k p n x)) =
      (CC star T B t).d p (p+1) (coColumn G ε T p n t h x) := by
  cases p with
  | ofNat s => exact coBoundaryPos G ε T hd s n t h x
  | negSucc k =>
    have hz : x = 0 := (T.reduced n _ (negLayer G (.negSucc k) (by omega))).elim x 0
    erw [hz,map_zero,map_zero,map_zero,map_zero]

/-- In homology p and n are the dimension and total degree of the target.
Keeping the two source indices explicit allows us to reverse the grading. -/
lemma hoBoundary (hd : BoundaryDegrees G ε) (p n t r l : ℤ)
    (hr : r = p+1) (hl : l = n+1) (h : l = r+t)
    (D : U.H l (G.L r).obj →+ U.H n (G.L p).obj) (e : HEq D (edgePush G U p n))
    (x : U.H l (G.L r).obj) :
    hoColumn G ε U p n t (by omega) (D x) =
      (HC star U B t).d r p (hoColumn G ε U r l t h x) := by
  subst r l
  rw [eq_of_heq e]
  have hn : n = p+t := by omega
  cases p with
  | ofNat s => exact hoBoundaryPos G ε U hd s n t hn x
  | negSucc k => exact (negHo U B (.negSucc k) t (by omega)).elim _ _

variable {f : CellularMap B.X F.X} (m : Induced G K f)

lemma coMap (hd : MapDegrees G K m) (p n t : ℤ) (h : n = p+t)
    (x : T.H n (K.L p).obj) :
    coColumn G ε T p n t h (pull T n (G.L p).obj (K.L p).obj (m.l p) x) =
      (coColumn K ε T p n t h x).comp (cellularM (B := B) (F := F) f p) := by
  cases p with
  | ofNat s =>
    refine coMatrix G K T (cs ε T s n t h) (cs ε T s n t h)
      (cellularM (B := B) (F := F) f s) (pull T n (G.L s).obj (K.L s).obj (m.l s)) ?_ x
    intro i j y
    rw [coEntry,hd s i j]
  | negSucc k => exact (negCo T B (.negSucc k) t (by omega)).elim _ _

lemma hoMap (hd : MapDegrees G K m) (p n t : ℤ) (h : n = p+t)
    (x : U.H n (G.L p).obj) :
    hoColumn K ε U p n t h (push U n (G.L p).obj (K.L p).obj (m.l p) x) =
      (cellularM (B := B) (F := F) f p).rTensor (U.H t star) (hoColumn G ε U p n t h x) := by
  cases p with
  | ofNat s =>
    refine hoMatrix G K U (hs ε U s n t h) (hs ε U s n t h)
      (cellularM (B := B) (F := F) f s) (push U n (G.L s).obj (K.L s).obj (m.l s)) ?_ x
    intro i j y
    rw [hoEntry,hd s i j]
  | negSucc k => exact (negHo U F (.negSucc k) t (by omega)).elim _ _

def coPage (hd : BoundaryDegrees G ε) : CoPage star T G where
  toRealization := coCouple G T
  e := coColumn G ε T
  d := coBoundary G ε T hd

def hoPage (hd : BoundaryDegrees G ε) : HoPage star U G where
  toRealization := hoCouple G U
  e p n := hoColumn G ε U (-p) (-n)
  d p n t h x := hoBoundary G ε U hd (-(p+1)) (-(n+1)) t (-p) (-n)
    (by omega) (by omega) h
    (((hoDiagram G U).j (p+1) (n+1)).comp ((hoDiagram G U).k p n)) (hoFirst G U p n) x

theorem coNatural (hg : BoundaryDegrees G ε) (hk : BoundaryDegrees K ε) :
    CoNatural m (coPage G ε T hg) (coPage K ε T hk) :=
  ⟨coComparison m T,fun _ _ _ => rfl,fun _ _ _ => rfl,coMap G K ε T m (mapDegrees G K m)⟩

theorem hoNatural (hg : BoundaryDegrees G ε) (hk : BoundaryDegrees K ε) :
    HoNatural m (hoPage G ε U hg) (hoPage K ε U hk) :=
  ⟨hoComparison m U,fun _ _ _ => rfl,fun _ _ _ => rfl,
    fun p n => hoMap G K ε U m (mapDegrees G K m) (-p) (-n)⟩
end

/-- Both skeletal exact couples, with the cellular description of the first
differential natural for cellular maps. The degree of a homological class is
recovered from the couple by negating both coordinates. -/
theorem incidence : IncidenceSpec.incidence.{u} := by
  obtain ⟨ε,hε⟩ := coherentSigns.{u}
  refine ⟨Exactness.cohomological,Exactness.homological,pointObj,geometry,?_⟩
  intro T U
  refine ⟨fun B => coPage (geometry B) ε T (hε _),fun B => hoPage (geometry B) ε U (hε _),?_⟩
  intro B F f
  obtain ⟨m⟩ := induced (geometry B) (geometry F) f
  exact ⟨m,coNatural _ _ ε T m (hε _) (hε _),hoNatural _ _ ε U m (hε _) (hε _)⟩

end IndexGeometry.TOP05.Incidence
