import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Convolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

noncomputable section
open JointGeometry.Spectra.Specs CategoryTheory Topology TopologicalSpace
open scoped OnePoint
namespace IndexGeometry.TOP05.Convolution
open OrthogonalSpec hiding Terms
open ConvolutionSpec
open private compactlyGenerated_prod_compact compactlyGenerated_quot compactlyGenerated_kification
  continuous_from_kification_id continuous_kprod_swap from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private intoK expLaw from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
universe u
variable {a b c d m n : ℕ}
variable (A B : Sp.{u})

theorem prodCG (T : Type u) [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T] :
    UCompactlyGeneratedSpace.{u} (J m n × T) := by
  let K := ULift.{u} (J m n)
  have : UCompactlyGeneratedSpace.{u} (T × K) := compactlyGenerated_prod_compact K
  let e : T × K ≃ₜ J m n × T := (Homeomorph.prodCongr (Homeomorph.refl T)
    Homeomorph.ulift).trans (Homeomorph.prodComm T _)
  exact uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced

abbrev L (n : ℕ) := weakHausdorffReflection (raw A B n)

theorem levelCG (n : ℕ) : IsCGWH (L A B n) := by
  have h : ∀ a b, UCompactlyGeneratedSpace.{u}
      (J (a+b) n × Spaces.product (A.val.level a) (B.val.level b)) := by
    intro a b
    let : UCompactlyGeneratedSpace.{u} (Spaces.product (A.val.level a) (B.val.level b)) :=
      @compactlyGenerated_kification.{u} (A.val.level a × B.val.level b) instTopologicalSpaceProd
    exact prodCG _
  have : UCompactlyGeneratedSpace.{u} (Terms A B n) := inferInstance
  exact weakHausdorffReflection_isCGWH (compactlyGenerated_quot (Rel A B n))

theorem iq (n : ℕ) : IsQuotientMap (inj A B n) :=
  isQuotientMap_quotient_mk'.comp isQuotientMap_quot_mk

theorem ic (a b n : ℕ) : Continuous (fun p : J (a+b) n ×
    Spaces.product (A.val.level a) (B.val.level b) => inj A B n ⟨a,b,p⟩) :=
  (iq A B n).continuous.comp (continuous_sigmaMk.comp continuous_sigmaMk)

theorem sound {p q : Terms A B n} (h : Rel A B n p q) : inj A B n p = inj A B n q :=
  congrArg (fun z : raw A B n => (Quotient.mk _ z : L A B n)) (Quot.sound h)

theorem base {p : Terms A B n} (h : deg A B n p) : inj A B n p = (L A B n).point :=
  sound A B (.collapse p _ h (.inl rfl))

def descend {T : BasedSpace.{u}} (ht : IsCGWH T) (f : Terms A B n → T)
    (hc : Continuous f) (hb : ∀ p, deg A B n p → f p = T.point)
    (hr : ∀ {a b c d} (i : J a c) (j : J b d) (k : J (c+d) n) x y,
      f ⟨a,b,compose k (directSum i j),x,y⟩ = f ⟨c,d,k,A.val.act i x,B.val.act j y⟩) :
    BasedMap (L A B n) T := by
  have h : ∀ p q, Rel A B n p q → f p = f q := by
    intro p q e
    cases e with
    | collapse p q hp hq => exact (hb p hp).trans (hb q hq).symm
    | balance i j k x y => exact hr i j k x y
  exact reflectionDesc (X := raw A B n) ht.2
    ⟨⟨Quot.lift f h,by apply continuous_quot_lift; exact hc⟩,hb _ (.inl rfl)⟩

def action (j : J m n) : BasedMap (L A B m) (L A B n) := by
  refine descend A B (levelCG A B n) (fun p =>
    inj A B n ⟨p.1,p.2.1,compose j p.2.2.1,p.2.2.2⟩) ?_ ?_ ?_
  · exact continuous_sigma fun a => continuous_sigma fun b =>
      (ic A B a b n).comp (((continuous_left j).comp continuous_fst).prodMk continuous_snd)
  · intro p h
    apply base
    exact h.imp_left fun e => (congrArg (compose j) e).trans (compose_infty j)
  · intro a b c d i k r x y
    dsimp only
    rw [compose_assoc]
    exact sound A B (.balance i k _ x y)

theorem actInj (j : J m n) (k : J (a+b) m) x y :
    action A B j (inj A B m ⟨a,b,k,x,y⟩) = inj A B n ⟨a,b,compose j k,x,y⟩ := rfl

def dayDiagram : Diagram.{u} where
  level := L A B
  act j := action A B j

theorem daySpec : IsSpectrum (dayDiagram A B) where
  convenient := levelCG A B
  continuous m n := by
    apply (iq A B m).continuous_lift_prod_right
    let g : (Σ a, (Σ b, J (a+b) m × Spaces.product (A.val.level a) (B.val.level b)) × J m n) →
        L A B n := fun p => action A B p.2.2 (inj A B m ⟨p.1,p.2.1⟩)
    have hg : Continuous g := by
      apply continuous_sigma
      intro a
      apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
      apply continuous_sigma
      intro b
      exact (ic A B a b n).comp
        ((Enriched.compC.comp (continuous_snd.prodMk continuous_fst.fst)).prodMk continuous_fst.snd)
    exact (hg.comp Homeomorph.sigmaProdDistrib.continuous).comp continuous_swap
  based j := (action A B j).point_eq
  infinity m n x := by
    obtain ⟨⟨a,b,k,x,y⟩,rfl⟩ := (iq A B m).surjective x
    exact base A B (p := ⟨a,b,compose ∞ k,x,y⟩) (.inl (infty_compose k))
  identity n x := by
    obtain ⟨⟨a,b,k,x,y⟩,rfl⟩ := (iq A B n).surjective x
    simp only [dayDiagram,actInj,unit_compose]
  composition := by
    intro l m n j i x
    obtain ⟨⟨a,b,k,x,y⟩,rfl⟩ := (iq A B l).surjective x
    simp only [dayDiagram,actInj,compose_assoc]

def day : Sp.{u} := ⟨dayDiagram A B,daySpec A B⟩
def canonical : Day A B (day A B) :=
  ⟨fun _ => Homeomorph.refl _, fun _ => rfl, fun _ _ _ _ => rfl⟩

theorem dayExists : ConvolutionSpec.dayExists.{u} := fun X Y => ⟨_,⟨canonical X Y⟩⟩

variable {A B} {D C : Sp.{u}} (t : Day A B D)

theorem onto (z : D.val.level n) :
    ∃ (a b : ℕ) (k : J (a+b) n), ∃ x y, z = t.equiv n (inj A B n ⟨a,b,k,x,y⟩) := by
  obtain ⟨⟨a,b,k,x,y⟩,h⟩ := (iq A B n).surjective ((t.equiv n).symm z)
  exact ⟨a,b,k,x,y,(congrArg (t.equiv n) h |>.trans ((t.equiv n).apply_symm_apply z)).symm⟩

theorem actP (k : J (a+b) n) x y :
    D.val.act k (t.p a b x y) = t.equiv n (inj A B n ⟨a,b,k,x,y⟩) := by
  rw [Day.p,t.action,compose_unit]

def pairing : Pairing A B D where
  pair := t.p
  cont a b := (t.equiv _).continuous.comp ((ic A B a b _).comp
    (continuous_const.prodMk continuous_id))
  left a b y := (congrArg (t.equiv _) (base A B (p := ⟨a,b,unit _,_,y⟩)
    (.inr (.inl rfl)))).trans (t.base _)
  right a b x := (congrArg (t.equiv _) (base A B (p := ⟨a,b,unit _,x,_⟩)
    (.inr (.inr rfl)))).trans (t.base _)
  nat := by
    intro a b c d i j x y
    rw [actP]
    have e := sound A B (.balance i j (unit _) x y)
    rw [unit_compose] at e
    exact congrArg (t.equiv _) e.symm

def postPair (q : Pairing A B D) (f : Map D C) : Pairing A B C where
  pair a b x y := f.level _ (q.pair a b x y)
  cont a b := (f.level _).hom.continuous.comp (q.cont a b)
  left a b y := (congrArg (f.level _) (q.left a b y)).trans (f.level _).point_eq
  right a b x := (congrArg (f.level _) (q.right a b x)).trans (f.level _).point_eq
  nat i j x y := (congrArg (f.level _) (q.nat i j x y)).trans (f.natural _ _)

def pairLevel (q : Pairing A B C) (n : ℕ) : BasedMap (L A B n) (C.val.level n) := by
  refine descend A B (C.property.convenient n)
    (fun p => C.val.act p.2.2.1 (q.pair _ _ p.2.2.2.1 p.2.2.2.2)) ?_ ?_ ?_
  · exact continuous_sigma fun a => continuous_sigma fun b => (C.property.continuous _ n).comp
      (continuous_fst.prodMk ((q.cont a b).comp continuous_snd))
  · intro p h
    rcases h with h|h|h
    · rw [h]; exact C.property.infinity _ _ _
    · rw [h,q.left]; exact C.property.based _
    · rw [h,q.right]; exact C.property.based _
  · intro a b c d i j k x y
    dsimp only
    rw [q.nat,C.property.composition]

def liftPair (q : Pairing A B C) : Map D C where
  level n := (pairLevel q n).comp
    ⟨⟨_,(t.equiv n).symm.continuous⟩,(t.equiv n).symm_apply_eq.mpr (t.base n).symm⟩
  natural := by
    intro m n j z
    obtain ⟨a,b,k,x,y,rfl⟩ := onto t z
    change pairLevel q n ((t.equiv n).symm _) =
      C.val.act j (pairLevel q m ((t.equiv m).symm _))
    rw [t.action,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
    exact C.property.composition j k _

theorem liftP (q : Pairing A B C) (a b : ℕ) x y :
    (liftPair t q).level _ (t.p a b x y) = q.pair a b x y := by
  change pairLevel q _ ((t.equiv _).symm (t.equiv _ _)) = _
  rw [Homeomorph.symm_apply_apply]
  exact C.property.identity _ _

theorem extP {f g : Map D C} (h : ∀ a b x y,
    f.level _ (t.p a b x y) = g.level _ (t.p a b x y)) : f = g := by
  apply Map.ext; funext n; apply BasedMap.ext; intro z
  obtain ⟨a,b,k,x,y,rfl⟩ := onto t z
  rw [← actP,f.natural,g.natural,h]

theorem pairExt {q r : Pairing A B C} (h : ∀ a b x y, q.pair a b x y = r.pair a b x y) :
    q = r := by
  cases q; cases r
  congr
  funext a b x y; exact h a b x y

def dayEquiv : Map D C ≃ Pairing A B C where
  toFun := postPair (pairing t)
  invFun := liftPair t
  left_inv f := extP t (liftP t (postPair (pairing t) f))
  right_inv q := pairExt (liftP t q)

theorem universal : ConvolutionSpec.universal.{u} :=
  fun _ _ _ t _ => ⟨dayEquiv t,fun _ _ _ _ _ => rfl⟩

theorem sectionExt {s t : SectionMap m A B} (h : ∀ i x, s.app i x = t.app i x) : s = t :=
  SectionMap.ext (funext fun i => BasedMap.ext (h i))

theorem evalC (A B : Sp.{u}) (m n : ℕ) :
    Continuous (X := endLevel A B m) (fun s => components A B m s n) := by
  let t := induced (components A B m) inferInstance
  letI := @compactlyGenerated.{u} _ t
  exact (continuous_apply n).comp (continuous_induced_rng.mp
    (@continuous_from_kification_id.{u} _ t))

theorem endCG (A B : Sp.{u}) (m : ℕ) : IsCGWH (endLevel A B m) := by
  let t := induced (components A B m) inferInstance
  refine ⟨@compactlyGenerated_kification.{u} _ t,?_⟩
  intro K f g
  convert isClosed_iInter (fun n => isClosed_iInter (fun x : A.val.level n =>
    (B.property.convenient (m+n)).2 K
      ⟨_,((evalC A B m n).comp f.continuous).eval_const x⟩
      ⟨_,((evalC A B m n).comp g.continuous).eval_const x⟩)) using 1
  ext k
  simp only [Set.mem_ofPred_eq,Set.mem_iInter]
  exact ⟨fun h n x => congrArg (fun s : SectionMap m A B => s.app n x) h,sectionExt⟩

theorem intoEnd {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (f : T → SectionMap m A B) :
    Continuous (Y := endLevel A B m) f ↔ ∀ n,
      Continuous[compactlyGenerated.{u} (T × A.val.level n),inferInstance]
        (fun p : T × A.val.level n => (f p.1).app n p.2) := by
  let t := induced (components A B m) inferInstance
  constructor
  · intro h n
    let := (A.property.convenient n).1
    exact (expLaw (fun z => components A B m (f z) n)).mp ((evalC A B m n).comp h)
  · intro h
    apply @intoK.{u} T _ _ t _ f
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro n
    let := (A.property.convenient n).1
    exact (expLaw (fun z => components A B m (f z) n)).mpr (h n)

theorem interchange {e g : ℕ} (f : J b c) (h : J a b) (i : J e g) (j : J d e) :
    compose (directSum f i) (directSum h j) = directSum (compose f h) (compose i j) :=
  Enriched.indexing.2.2.2.2.2.2 _ _ _ _ _ _ f h i j

theorem dsUnit (a b : ℕ) : directSum (unit a) (unit b) = unit (a+b) :=
  Enriched.indexing.2.2.2.2.2.1 a b

def actEnd (j : J m n) (s : SectionMap m A B) : SectionMap n A B where
  app a := ⟨⟨fun x => B.val.act (directSum j (unit a)) (s.app a x),
    (B.property.continuous _ _).comp (continuous_const.prodMk (s.app a).hom.continuous)⟩,by
      change B.val.act _ (s.app a _) = _
      rw [(s.app a).point_eq,B.property.based]⟩
  comm := by
    intro a b k x
    change B.val.act _ (s.app b _) = B.val.act _ (B.val.act _ (s.app a x))
    rw [s.comm,← B.property.composition,← B.property.composition,interchange,interchange]
    simp

def endDiagram (A B : Sp.{u}) : Diagram.{u} where
  level := endLevel A B
  act := actEnd

theorem endSpec (A B : Sp.{u}) : IsSpectrum (endDiagram A B) where
  convenient := endCG A B
  continuous m n := by
    let := (endCG A B m).1
    let := prodCG (m := m) (n := n) (endLevel A B m)
    apply (intoEnd (fun p : J m n × endLevel A B m => actEnd p.1 (A := A) (B := B) p.2)).mpr
    intro i
    apply continuous_from_compactlyGenerated
    intro K g
    let x : C(K,A.val.level i) := ⟨_,g.continuous.snd⟩
    have h := ((ContinuousMap.continuous_precomp (Z := B.val.level (m+i)) x).comp
      ((evalC A B m i).comp g.continuous.fst.snd)).eval continuous_id
    exact (B.property.continuous _ _).comp
      ((Enriched.dsC.comp (g.continuous.fst.fst.prodMk (continuous_const (y := unit i)))).prodMk h)
  infinity m n s := by
    apply sectionExt
    intro i x
    exact B.property.infinity _ _ _
  based j := sectionExt fun _ _ => B.property.based _
  identity n s := by
    apply sectionExt
    intro i x
    change B.val.act (directSum (unit n) (unit i)) _ = _
    rw [dsUnit,B.property.identity]
  composition := by
    intro l m n j k s
    apply sectionExt
    intro i x
    change B.val.act (directSum (compose j k) (unit i)) _ =
      B.val.act (directSum j (unit i)) (B.val.act (directSum k (unit i)) _)
    rw [← B.property.composition,interchange,unit_compose]

def internal (A B : Sp.{u}) : EndData A B :=
  ⟨endDiagram A B,endSpec A B,fun _ => Homeomorph.refl _,fun _ => rfl,fun _ _ _ _ => rfl⟩

theorem endExists : ConvolutionSpec.endExists.{u} := fun A B => ⟨internal A B⟩

variable (h : EndData B C)
abbrev obj : Sp.{u} := ⟨h.diagram,h.valid⟩

def uncurry (f : Map A (obj h)) : Pairing A B C where
  pair a b x y := (show SectionMap a B C from h.equiv a (f.level a x)).app b y
  cont a b := by
    let := (A.property.convenient a).1
    exact (intoEnd (fun x : A.val.level a =>
      (show SectionMap a B C from h.equiv a (f.level a x)))).mp
        ((h.equiv a).continuous.comp (f.level a).hom.continuous) b
  left a b y := by rw [(f.level a).point_eq,h.base]; rfl
  right a b x := ((show SectionMap a B C from h.equiv a (f.level a x)).app b).point_eq
  nat := by
    intro a b c d i j x y
    rw [f.natural]
    change (show SectionMap c B C from h.equiv c (h.diagram.act i _)).app d _ = _
    rw [h.action,SectionMap.comm,← C.property.composition,interchange,compose_unit,unit_compose]

def sectionOf (q : Pairing A B C) (a : ℕ) (x : A.val.level a) : SectionMap a B C where
  app b := ⟨⟨q.pair a b x,by
    let := (B.property.convenient b).1
    exact (q.cont a b).comp (show Continuous (Y := Spaces.product (A.val.level a) (B.val.level b))
      (fun y : B.val.level b => (x,y)) from @intoK.{u} _ (A.val.level a × B.val.level b) _ instTopologicalSpaceProd _ _ (continuous_const.prodMk continuous_id))⟩,
      q.right a b x⟩
  comm := by
    intro b d j y
    have e := q.nat (unit a) j x y
    rw [A.property.identity] at e
    exact e

def curry (q : Pairing A B C) : Map A (obj h) where
  level a := ⟨⟨fun x => (h.equiv a).symm (sectionOf q a x),by
    let := (A.property.convenient a).1
    exact (h.equiv a).symm.continuous.comp ((intoEnd (sectionOf q a)).mpr (q.cont a))⟩,by
      apply (h.equiv a).injective
      change h.equiv a ((h.equiv a).symm _) = h.equiv a (h.diagram.level a).point
      erw [Homeomorph.apply_symm_apply,h.base]
      exact sectionExt (q.left a)⟩
  natural := by
    intro a c i x
    apply (h.equiv c).injective
    change h.equiv c ((h.equiv c).symm _) = h.equiv c (h.diagram.act i ((h.equiv a).symm _))
    erw [Homeomorph.apply_symm_apply]
    apply sectionExt
    intro b y
    erw [h.action,Homeomorph.apply_symm_apply]
    have e := q.nat i (unit b) x y
    rw [B.property.identity] at e
    exact e

def endEquiv : Map A (obj h) ≃ Pairing A B C where
  toFun := uncurry h
  invFun := curry h
  left_inv f := by
    apply Map.ext; funext n; apply BasedMap.ext; intro x
    exact (h.equiv n).symm_apply_apply (f.level n x)
  right_inv q := by
    apply pairExt
    intro a b x y
    exact congrArg (fun s : SectionMap a B C => s.app b y)
      ((h.equiv a).apply_symm_apply (sectionOf q a x))

theorem closed : ConvolutionSpec.closed.{u} :=
  fun _ _ _ h => ⟨endEquiv h,fun _ _ _ _ _ => rfl⟩

open Enriched SpaceBridge
open private continuous_kprod_lift_left continuous_kprod_lift_right continuous_to_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

def spaceSmash (K N : Spaces.Objects.{u}) : Spaces.Objects.{u} :=
  ⟨smash K.val N.val,smash_isCGWH _ _ K.property N.property⟩

variable (K N : Spaces.Objects.{u})

def onCell {T : Type u} (z : T) (f : J a b → K.val → T)
    (h : ∀ j x, j = ∞ ∨ x = K.val.point → f j x = z) : (free a K).level b → T :=
  Quot.lift (fun p : ULift.{u} (J a b) × K.val => f p.1.down p.2)
    (fun p q e => (h _ _ (e.1.imp_left (congrArg ULift.down))).trans
      (h _ _ (e.2.imp_left (congrArg ULift.down))).symm)

theorem dsBase (i : J a b) (j : J c d) (h : i = ∞ ∨ j = ∞) : directSum i j = ∞ := by
  rcases h with rfl|rfl <;> first | cases i <;> rfl | cases j <;> rfl

def freePairFn (a b m n : ℕ) :
    (free a K).level m → (free b N).level n → (free (a+b) (spaceSmash K N)).level (m+n) := by
  refine onCell K (fun _ => ((free (a+b) (spaceSmash K N)).level (m+n)).point)
    (fun i x => onCell N ((free (a+b) (spaceSmash K N)).level (m+n)).point (fun j y =>
      cell (spaceSmash K N) (directSum i j) (smashPoint _ _ x y)) ?_) ?_
  · intro j y h
    apply cellBase
    exact h.imp (fun e => dsBase _ _ (.inr e)) (fun e => smashBase (.inr e))
  · intro i x h
    funext z
    obtain ⟨⟨j,y⟩,rfl⟩ := (cellQ N).surjective z
    exact cellBase (spaceSmash K N) (directSum i j) (smashPoint _ _ x y)
      (h.imp (fun e => dsBase _ _ (.inl e)) (fun e => smashBase (.inl e)))

theorem freePairCell (i : J a m) (j : J b n) x y :
    freePairFn K N a b m n (cell K i x) (cell N j y) =
    cell (spaceSmash K N) (directSum i j) (smashPoint _ _ x y) := rfl

def freePair (a b : ℕ) : Pairing (F K a) (F N b) (F (spaceSmash K N) (a+b)) where
  pair := freePairFn K N a b
  cont m n := by
    let := K.property.1
    let := N.property.1
    let := prodCG (m := a) (n := m) K.val
    let := prodCG (m := b) (n := n) N.val
    apply continuous_kprod_lift_left (cellQ (a := a) (b := m) K)
    apply continuous_kprod_lift_right (cellQ (a := b) (b := n) N)
    apply continuous_from_compactlyGenerated
    intro T g
    have hc : Continuous (Y := Spaces.product K.val N.val) (fun z => ((g z).1.2,(g z).2.2)) :=
      continuous_to_kification (K := T) ⟨_,g.continuous.fst.snd.prodMk g.continuous.snd.snd⟩
    exact (cellQ (spaceSmash K N)).continuous.comp
      ((dsC.comp (g.continuous.fst.fst.prodMk g.continuous.snd.fst)).prodMk
        ((smashQ K.val N.val).continuous.comp hc))
  left m n z := by
    obtain ⟨⟨j,y⟩,rfl⟩ := (cellQ N).surjective z
    exact cellBase (spaceSmash K N) (directSum (∞ : J a m) j)
      (smashPoint _ _ K.val.point y) (.inl (dsBase _ _ (.inl rfl)))
  right m n z := by
    obtain ⟨⟨i,x⟩,rfl⟩ := (cellQ K).surjective z
    exact cellBase (spaceSmash K N) (directSum i (∞ : J b n))
      (smashPoint _ _ x N.val.point) (.inl (dsBase _ _ (.inr rfl)))
  nat := by
    intro m n p q i j x y
    obtain ⟨⟨k,x⟩,rfl⟩ := (cellQ K).surjective x
    obtain ⟨⟨l,y⟩,rfl⟩ := (cellQ N).surjective y
    exact congrArg (fun r => cell (spaceSmash K N) r (smashPoint _ _ x y))
      (interchange i k j l).symm

def smashDesc {X Y Z : BasedSpace.{u}} (f : X → Y → Z)
    (hc : Continuous (X := Spaces.product X Y) (fun p => f p.1 p.2))
    (hl : ∀ y, f X.point y = Z.point) (hr : ∀ x, f x Y.point = Z.point) :
    BasedMap (smash X Y) Z := by
  have h (p : X × Y) (e : p.1 = X.point ∨ p.2 = Y.point) : f p.1 p.2 = Z.point := by
    rcases e with e|e
    · rw [e,hl]
    · rw [e,hr]
  refine ⟨⟨Quot.lift (fun p : X × Y => f p.1 p.2)
    (fun p q e => (h p e.1).trans (h q e.2).symm),?_⟩,hl _⟩
  exact (smashQ X Y).continuous_iff.mpr hc

theorem kpMap {X Y Z W : BasedSpace.{u}} (f : BasedMap X Z) (g : BasedMap Y W) :
    Continuous (X := Spaces.product X Y) (Y := Spaces.product Z W)
      (fun p => (f p.1,g p.2)) := by
  apply @continuous_from_compactlyGenerated (X × Y) (Z × W) instTopologicalSpaceProd
    (compactlyGenerated.{u} _) _
  intro T k
  exact continuous_to_kification (K := T) ⟨_, (f.hom.continuous.comp k.continuous.fst).prodMk
    (g.hom.continuous.comp k.continuous.snd)⟩

variable {K N} (r : Day (F K a) (F N b) D)

def freeBack : Map (F (spaceSmash K N) (a+b)) D := by
  apply freeLift
  refine smashDesc (fun x y => r.p a b (generator K a x) (generator N b y))
    (((pairing r).cont a b).comp (kpMap (generator K a) (generator N b))) ?_ ?_
  · intro y; rw [(generator K a).point_eq]; exact (pairing r).left _ _ _
  · intro x; rw [(generator N b).point_eq]; exact (pairing r).right _ _ _

theorem freeBackCell (k : J (a+b) n) x y :
    (freeBack r).level _ (cell (spaceSmash K N) k (smashPoint _ _ x y)) =
      D.val.act k (r.p a b (generator K a x) (generator N b y)) := rfl

def freeIso : D ≅ F (spaceSmash K N) (a+b) where
  hom := liftPair r (freePair K N a b)
  inv := freeBack r
  hom_inv_id := by
    apply extP r
    intro m n x y
    obtain ⟨⟨i,x⟩,rfl⟩ := (cellQ K).surjective x
    obtain ⟨⟨j,y⟩,rfl⟩ := (cellQ N).surjective y
    change (freeBack r).level _ ((liftPair r (freePair K N a b)).level _ _) = r.p _ _ _ _
    erw [liftP]
    have e := (pairing r).nat i j (cell K (unit a) x) (cell N (unit b) y)
    change r.p m n (cell K (compose i (unit a)) x) (cell N (compose j (unit b)) y) = _ at e
    rw [compose_unit,compose_unit] at e
    exact e.symm
  inv_hom_id := by
    apply Map.ext; funext n; apply BasedMap.ext; intro z
    obtain ⟨⟨k,z⟩,rfl⟩ := (cellQ (spaceSmash K N)).surjective z
    obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ K.val N.val).surjective z
    change (liftPair r (freePair K N a b)).level _ ((freeBack r).level _
      (cell (spaceSmash K N) k (smashPoint _ _ x y))) = cell _ _ _
    rw [freeBackCell,Map.natural,liftP]
    change cell (spaceSmash K N) (compose k (directSum (unit a) (unit b))) _ = _
    rw [dsUnit,compose_unit]

theorem freeSmash : ConvolutionSpec.freeSmash.{u} :=
  fun a b K N => ⟨freeSpec K a,freeSpec N b,spaceSmash K N,rfl,freeSpec _ _,fun _ r => ⟨freeIso r⟩⟩

theorem splitZero (x : V a) : (split a 0 x).ofLp.1 = x := by
  ext i
  rfl

theorem joinZero (x : V a) (y : V 0) : (split a 0).symm (WithLp.toLp 2 (x,y)) = x := by
  apply (split a 0).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (WithLp.toLp 2) (Prod.ext (splitZero x).symm (Subsingleton.elim _ _))

theorem dsZero (i : J a b) : directSum i (unit 0) = i := by
  cases i using OnePoint.rec with
  | infty => rfl
  | coe i =>
    apply congrArg OnePoint.some
    apply closed_coords.injective
    apply Prod.ext
    · funext x
      change (split b 0).symm (WithLp.toLp 2 (i.emb ((split a 0 x).ofLp.1),_)) = i.emb x
      rw [joinZero,splitZero]
    · exact joinZero _ _

variable (A K)
def tensorLevel (n : ℕ) := smash (A.val.level n) K.val

def tensorAct (j : J m n) : BasedMap (tensorLevel A K m) (tensorLevel A K n) :=
  smashDesc (fun x y => smashPoint _ _ (A.val.act j x) y)
    ((smashQ _ _).continuous.comp (kpMap
      (show BasedMap (A.val.level m) (A.val.level n) from
        ⟨⟨_,(A.property.continuous m n).comp (continuous_const.prodMk continuous_id)⟩,
          A.property.based j⟩) (BasedMap.id _)))
    (fun _ => smashBase (.inl (A.property.based j))) (fun _ => smashBase (.inr rfl))

def tensDiag : Diagram.{u} where
  level := tensorLevel A K
  act j := tensorAct A K j

theorem tensValid : IsSpectrum (tensDiag A K) where
  convenient n := smash_isCGWH _ _ (A.property.convenient n) K.property
  continuous m n := by
    apply (smashQ (A.val.level m) K.val).continuous_lift_prod_right
    have : UCompactlyGeneratedSpace.{u} (Spaces.product (A.val.level m) K.val) :=
      @compactlyGenerated_kification.{u} (A.val.level m × K.val) instTopologicalSpaceProd
    let := prodCG (m := m) (n := n) (Spaces.product (A.val.level m) K.val)
    refine (smashQ (A.val.level n) K.val).continuous.comp
      (f := fun p : J m n × Spaces.product (A.val.level m) K.val => (show Spaces.product (A.val.level n) K.val from (A.val.act p.1 p.2.1,p.2.2))) ?_
    apply @intoK.{u} _ (A.val.level n × K.val) _ instTopologicalSpaceProd _ _
    have h : Continuous (X := Spaces.product (A.val.level m) K.val)
        (fun p => ((p.1,p.2) : A.val.level m × K.val)) :=
      @continuous_from_kification_id.{u} (A.val.level m × K.val) instTopologicalSpaceProd
    exact ((A.property.continuous m n).comp (continuous_fst.prodMk
      (h.fst.comp continuous_snd))).prodMk (h.snd.comp continuous_snd)
  based j := (tensorAct A K j).point_eq
  infinity m n z := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ (A.val.level m) K.val).surjective z
    exact smashBase (X := A.val.level n) (A := K.val) (a := y) (.inl (A.property.infinity m n x))
  identity n z := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ (A.val.level n) K.val).surjective z
    exact congrArg (fun x => smashPoint _ K.val x y) (A.property.identity n x)
  composition := by
    intro l m n j i z
    obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ (A.val.level l) K.val).surjective z
    exact congrArg (fun x => smashPoint _ K.val x y) (A.property.composition j i x)

def tens : Sp.{u} := ⟨tensDiag A K,tensValid A K⟩

def tensPair : Pairing A (F K 0) (tens A K) where
  pair m n x := onCell K (tensorLevel A K (m+n)).point
    (fun i y => smashPoint _ _ (A.val.act (directSum (unit m) i) x) y) (by
      intro i y e
      apply smashBase
      rcases e with e|e
      · rw [e,dsBase _ _ (.inr rfl)]; exact .inl (A.property.infinity _ _ x)
      · exact .inr e)
  cont m n := by
    let := K.property.1
    let := prodCG (m := 0) (n := n) K.val
    apply continuous_kprod_lift_right (cellQ (a := 0) (b := n) K)
    apply continuous_from_compactlyGenerated
    intro T g
    exact (smashQ (A.val.level (m+n)) K.val).continuous.comp
      (continuous_to_kification (K := T) ⟨_,((A.property.continuous m (m+n)).comp
        ((dsC.comp ((continuous_const (y := unit m)).prodMk g.continuous.snd.fst)).prodMk
          g.continuous.fst)).prodMk g.continuous.snd.snd⟩)
  left m n z := by
    obtain ⟨⟨i,y⟩,rfl⟩ := (cellQ K).surjective z
    exact smashBase (A := K.val) (a := y) (.inl (A.property.based (directSum (unit m) i)))
  right m n x := smashBase (X := A.val.level (m+n)) (A := K.val)
    (x := A.val.act (directSum (unit m) (∞ : J 0 n)) x) (.inr rfl)
  nat := by
    intro m n c d i j x z
    obtain ⟨⟨k,y⟩,rfl⟩ := (cellQ K).surjective z
    apply congrArg (fun x => smashPoint (A.val.level (c+d)) K.val x y)
      (show A.val.act (directSum (unit c) (compose j k)) (A.val.act i x) =
        A.val.act (directSum i j) (A.val.act (directSum (unit m) k) x) from ?_)
    rw [← A.property.composition,← A.property.composition,interchange,compose_unit,
      ← unit_compose i,← compose_unit (compose j k),← interchange,dsZero,compose_unit,unit_compose]

variable {A K} (uD : Day A (F K 0) D)

def tensTo (n : ℕ) : BasedMap (tensorLevel A K n) (D.val.level n) :=
  smashDesc (fun x y => uD.p n 0 x (generator K 0 y))
    (((pairing uD).cont n 0).comp (kpMap (BasedMap.id _) (generator K 0)))
    (fun _ => (pairing uD).left _ _ _) (fun x => by
      rw [(generator K 0).point_eq]; exact (pairing uD).right _ _ _)

def tensMap : Map (tens A K) D where
  level := tensTo uD
  natural := by
    intro m n i z
    obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ (A.val.level m) K.val).surjective z
    have e := (pairing uD).nat i (unit 0) x (generator K 0 y)
    rw [(F K 0).property.identity,dsZero] at e
    exact e

theorem tensor : ConvolutionSpec.tensor.{u} := by
  intro A K
  refine ⟨freeSpec K 0,?_⟩
  intro D t
  let f := tensMap (A := A) (K := K) t
  let g := liftPair t (tensPair A K)
  have e : (show Map D D from (show D ⟶ tens A K from g) ≫ f) =
      (show Map D D from 𝟙 D) := by
    apply extP t
    intro a b x z
    obtain ⟨⟨j,y⟩,rfl⟩ := (cellQ K).surjective z
    change f.level _ ((liftPair t (tensPair A K)).level _ _) = t.p _ _ _ _
    erw [liftP]
    have h := (pairing t).nat (unit a) j x (cell K (unit 0) y)
    rw [A.property.identity] at h
    change t.p a b x (cell K (compose j (unit 0)) y) = _ at h
    rw [compose_unit] at h
    exact ((pairing t).nat (directSum (unit a) j) (unit 0) x (generator K 0 y) |>
      fun w => by erw [(F K 0).property.identity,dsZero] at w; exact w.trans h.symm)
  refine ⟨fun n => {
    toFun := f.level n
    invFun := g.level n
    continuous_toFun := (f.level n).hom.continuous
    continuous_invFun := (g.level n).hom.continuous
    right_inv := fun z => congrArg (fun k : Map D D => k.level n z) e
    left_inv := ?_ }, fun _ _ _ => rfl⟩
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ (A.val.level _) K.val).surjective z
  refine (liftP t (tensPair A K) _ 0 x (generator K 0 y)).trans ?_
  exact congrArg (fun z => smashPoint _ K.val z y)
    (show A.val.act (directSum (unit _) (unit 0)) x = x by rw [dsUnit,A.property.identity])

/- Functoriality and the point-set adjunction. -/
def pair (A B : Sp.{u}) := pairing (canonical A B)
def p (A B : Sp.{u}) (a b : ℕ) := (pair A B).pair a b

def pre {X Y : Sp.{u}} (q : Pairing X Y C) (f : Map A X) (g : Map B Y) :
    Pairing A B C where
  pair a b x y := q.pair a b (f.level _ x) (g.level _ y)
  cont a b := (q.cont a b).comp (kpMap (f.level a) (g.level b))
  left a b y := by rw [(f.level a).point_eq,q.left]
  right a b x := by rw [(g.level b).point_eq,q.right]
  nat i j x y := by rw [f.natural,g.natural,q.nat]

def mul (f : Map A B) (g : Map C D) : Map (day A C) (day B D) :=
  liftPair (canonical A C) (pre (pair B D) f g)

theorem mulP (f : Map A B) (g : Map C D) (a b : ℕ) x y :
    (mul f g).level _ (p A C a b x y) = p B D a b (f.level a x) (g.level b y) :=
  liftP _ (pre (pair B D) f g) _ _ _ _

theorem extDay {f g : Map (day A B) C} (e : ∀ a b x y,
    f.level _ (p A B a b x y) = g.level _ (p A B a b x y)) : f = g :=
  extP (canonical A B) e

def one (A : Sp.{u}) : Map A A := 𝟙 A
theorem oneP (A : Sp.{u}) (a : ℕ) (x : A.val.level a) : (one A).level a x = x := rfl

theorem mulId (A B : Sp.{u}) : mul (one A) (one B) = one (day A B) :=
  extDay fun a b x y => mulP _ _ a b x y

theorem mulComp {E G : Sp.{u}} (f : Map A B) (g : Map C D) (i : Map B E) (j : Map D G) :
    (show day A C ⟶ day B D from mul f g) ≫ mul i j =
      mul (show Map A E from (show A ⟶ B from f) ≫ i)
        (show Map C G from (show C ⟶ D from g) ≫ j) := by
  apply extDay
  intro a b x y
  change (mul i j).level (a+b) ((mul f g).level (a+b) (p A C a b x y)) = _
  rw [mulP,mulP,mulP]
  rfl

def byRight (B : Sp.{u}) : Sp.{u} ⥤ Sp.{u} where
  obj A := day A B
  map f := mul f (one B)
  map_id A := mulId A B
  map_comp f g := (mulComp f (one B) g (one B)).symm

def homE (B A C : Sp.{u}) :
    ((byRight B).obj A ⟶ C) ≃ (A ⟶ obj (internal B C)) :=
  (dayEquiv (canonical A B)).trans (endEquiv (internal B C)).symm

theorem homNat (B X A C : Sp.{u}) (f : X ⟶ A) (g : (byRight B).obj A ⟶ C) :
    homE B X C ((byRight B).map f ≫ g) = f ≫ homE B A C g := by
  apply Map.ext; funext a; apply BasedMap.ext; intro x
  apply sectionExt
  intro b y
  exact congrArg ((show Map (day A B) C from g).level _)
    (mulP (show Map X A from f) (one B) a b x y)

def rightF (B : Sp.{u}) := Adjunction.rightAdjointOfEquiv (F := byRight B)
  (G_obj := fun C => obj (internal B C)) (homE B) (homNat B)

def adj (B : Sp.{u}) : byRight B ⊣ rightF B :=
  Adjunction.adjunctionOfEquivRight (homE B) (homNat B)

open scoped RealInnerProductSpace
def fstV (a b : ℕ) (x : V (a+b)) := (split a b x).ofLp.1
def sndV (a b : ℕ) (x : V (a+b)) := (split a b x).ofLp.2

@[simp] theorem fstJoin (x : V a) (y : V b) : fstV a b (joinV x y) = x := by
  simp [fstV,joinV]
@[simp] theorem sndJoin (x : V a) (y : V b) : sndV a b (joinV x y) = y := by
  simp [sndV,joinV]

theorem decomp (x : V (a+b)) : ∃ (y : V a) (z : V b), x = joinV y z :=
  ⟨fstV a b x,sndV a b x,((split a b).symm_apply_apply x).symm⟩

theorem innerJoin (x x' : V a) (y y' : V b) :
    ⟪joinV x y, joinV x' y'⟫ = ⟪x,x'⟫ + ⟪y,y'⟫ := by
  unfold joinV
  rw [LinearIsometryEquiv.inner_map_map,WithLp.prod_inner_apply]

def perm (f : V a → V b) (h : ∀ x y, ⟪f x,f y⟫ = ⟪x,y⟫) : J a b := by
  let l : V a →ₗ[ℝ] V b := {
    toFun := f
    map_add' := by
      intro x y
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,h]
      ring
    map_smul' := by
      intro r x
      change f (r • x) = r • f x
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,h]
      ring }
  exact OnePoint.some ⟨l.isometryOfInner h,0,by simp⟩

def sw (a b : ℕ) : J (a+b) (b+a) :=
  perm (fun x => joinV (sndV a b x) (fstV a b x)) (by
    intro x y
    obtain ⟨_,_,rfl⟩ := decomp x
    obtain ⟨_,_,rfl⟩ := decomp y
    simp [innerJoin,add_comm])

def re (a b c : ℕ) : J (a+(b+c)) (a+b+c) :=
  perm (fun x => joinV (joinV (fstV a (b+c) x) (fstV b c (sndV a (b+c) x)))
    (sndV b c (sndV a (b+c) x))) (by
      intro x y
      obtain ⟨_,x,rfl⟩ := decomp x
      obtain ⟨_,y,rfl⟩ := decomp y
      obtain ⟨_,_,rfl⟩ := decomp x
      obtain ⟨_,_,rfl⟩ := decomp y
      simp [innerJoin,add_assoc])

def un (a b c : ℕ) : J (a+b+c) (a+(b+c)) :=
  perm (fun x => joinV (fstV a b (fstV (a+b) c x))
    (joinV (sndV a b (fstV (a+b) c x)) (sndV (a+b) c x))) (by
      intro x y
      obtain ⟨x,_,rfl⟩ := decomp x
      obtain ⟨y,_,rfl⟩ := decomp y
      obtain ⟨_,_,rfl⟩ := decomp x
      obtain ⟨_,_,rfl⟩ := decomp y
      simp [innerJoin,add_assoc])

def sends (j : J a b) (x : V a) (y : V b) : Prop :=
  ∃ t : Total a b, j = OnePoint.some t ∧ t.vec + t.emb x = y

theorem jext {i j : J a b} (h : ∀ x, ∃ y, sends i x y ∧ sends j x y) : i = j := by
  obtain ⟨y,⟨p,rfl,e⟩,⟨q,rfl,k⟩⟩ := h 0
  simp only [map_zero,add_zero] at e k
  apply congrArg OnePoint.some
  apply closed_coords.injective
  apply Prod.ext
  · funext x
    obtain ⟨_,⟨_,e',r⟩,⟨_,k',s⟩⟩ := h x
    cases e'; cases k'
    rw [e] at r
    rw [k] at s
    exact add_left_cancel (r.trans s.symm)
  · exact e.trans k.symm

theorem sends.comp {i : J a b} {j : J b c} {x y z}
    (h : sends i x y) (g : sends j y z) : sends (compose j i) x z := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  refine ⟨_,rfl,?_⟩
  change q.vec + q.emb p.vec + q.emb (p.emb x) = _
  rw [map_add,add_assoc]

theorem sends.ds {i : J a b} {j : J c d} {x y z w}
    (h : sends i x y) (g : sends j z w) :
    sends (directSum i j) (joinV x z) (joinV y w) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  refine ⟨_,rfl,?_⟩
  change (split b d).symm _ + (split b d).symm (block p.emb q.emb (split a c (joinV x z))) = _
  unfold joinV
  rw [LinearIsometryEquiv.apply_symm_apply,← map_add]
  rfl

theorem sUnit (x : V a) : sends (unit a) x x := ⟨_,rfl,zero_add _⟩
theorem sSome (i : Total a b) (x : V a) :
    sends (OnePoint.some i) x (i.vec + i.emb x) := ⟨_,rfl,rfl⟩

theorem ofReal {i : J a b} {x y} (h : realizes i x y) : sends i x y := by
  obtain ⟨p,rfl,e,rfl⟩ := h
  exact ⟨_,rfl,by rw [e,zero_add]⟩

theorem permReal (f : V a → V b) (h) (x : V a) : realizes (perm f h) x (f x) :=
  ⟨_,rfl,rfl,rfl⟩

theorem swReal (x : V a) (y : V b) : realizes (sw a b) (joinV x y) (joinV y x) := by
  unfold sw
  simpa using permReal (fun z => joinV (sndV a b z) (fstV a b z))
    (by intro u v; obtain ⟨_,_,rfl⟩ := decomp u; obtain ⟨_,_,rfl⟩ := decomp v
        simp [innerJoin,add_comm]) (joinV x y)

theorem reReal (x : V a) (y : V b) (z : V c) :
    realizes (re a b c) (joinV x (joinV y z)) (joinV (joinV x y) z) := by
  unfold re
  refine ⟨_,rfl,rfl,?_⟩
  change joinV (joinV (fstV a (b+c) (joinV x (joinV y z))) (fstV b c (sndV a (b+c) (joinV x (joinV y z))))) (sndV b c (sndV a (b+c) (joinV x (joinV y z)))) = _
  simp

theorem sSw (x : V a) (y : V b) : sends (sw a b) (joinV x y) (joinV y x) := ofReal (swReal x y)
theorem sRe (x : V a) (y : V b) (z : V c) : sends (re a b c) (joinV x (joinV y z)) (joinV (joinV x y) z) := ofReal (reReal x y z)
theorem sUn (x : V a) (y : V b) (z : V c) :
    sends (un a b c) (joinV (joinV x y) z) (joinV x (joinV y z)) := by
  unfold un
  apply ofReal
  refine ⟨_,rfl,rfl,?_⟩
  change joinV (fstV a b (fstV (a+b) c (joinV (joinV x y) z))) (joinV (sndV a b (fstV (a+b) c (joinV (joinV x y) z))) (sndV (a+b) c (joinV (joinV x y) z))) = _
  simp

@[simp] theorem dsInfL (i : J a b) : directSum (∞ : J m n) i = ∞ := dsBase _ _ (.inl rfl)
@[simp] theorem dsInfR (i : J a b) : directSum i (∞ : J m n) = ∞ := dsBase _ _ (.inr rfl)

theorem swNat (i : J a b) (j : J c d) :
    compose (sw b d) (directSum i j) = compose (directSum j i) (sw a c) := by
  cases i using OnePoint.rec <;> cases j using OnePoint.rec <;> try simp
  rename_i i j
  apply jext; intro w
  obtain ⟨x,y,rfl⟩ := decomp w
  exact ⟨_,((sSome i x).ds (sSome j y)).comp (sSw _ _),
    (sSw x y).comp ((sSome j y).ds (sSome i x))⟩

theorem reNat {e f : ℕ} (i : J a b) (j : J c d) (k : J e f) :
    compose (re b d f) (directSum i (directSum j k)) =
      compose (directSum (directSum i j) k) (re a c e) := by
  cases i using OnePoint.rec <;> cases j using OnePoint.rec <;> cases k using OnePoint.rec <;> try simp
  rename_i i j k
  apply jext; intro w
  obtain ⟨x,w,rfl⟩ := decomp w
  obtain ⟨y,z,rfl⟩ := decomp w
  exact ⟨_,((sSome i x).ds ((sSome j y).ds (sSome k z))).comp (sRe _ _ _),
    (sRe x y z).comp (((sSome i x).ds (sSome j y)).ds (sSome k z))⟩

theorem swSw (a b : ℕ) : compose (sw b a) (sw a b) = unit _ := by
  apply jext; intro w
  obtain ⟨x,y,rfl⟩ := decomp w
  exact ⟨_,(sSw x y).comp (sSw _ _),sUnit _⟩

theorem pNat (A B : Sp.{u}) (i : J a b) (j : J c d) x y :
    p A B b d (A.val.act i x) (B.val.act j y) =
      (day A B).val.act (directSum i j) (p A B a c x y) := (pair A B).nat i j x y

theorem pL (A B : Sp.{u}) (i : J a b) (d : ℕ) x y :
    p A B b d (A.val.act i x) y =
      (day A B).val.act (directSum i (unit d)) (p A B a d x y) := by
  simpa only [B.property.identity] using pNat A B i (unit d) x y
theorem pR (A B : Sp.{u}) (b : ℕ) (j : J c d) x y :
    p A B b d x (B.val.act j y) =
      (day A B).val.act (directSum (unit b) j) (p A B b c x y) := by
  simpa only [A.property.identity] using pNat A B (unit b) j x y

theorem swapC (X Y : BasedSpace.{u}) : Continuous (X := Spaces.product X Y) (Y := Spaces.product Y X) (fun p => (p.2,p.1)) := @continuous_kprod_swap.{u} X Y _ _

def flipPair (q : Pairing A B C) : Pairing B A C where
  pair a b x y := C.val.act (sw b a) (q.pair b a y x)
  cont a b := (C.property.continuous _ _).comp
    (continuous_const.prodMk ((q.cont b a).comp
      (swapC (B.val.level a) (A.val.level b))))
  left a b y := by rw [q.right,C.property.based]
  right a b x := by rw [q.left,C.property.based]
  nat i j x y := by rw [q.nat,← C.property.composition,swNat,C.property.composition]

def braid (A B : Sp.{u}) : Map (day A B) (day B A) :=
  liftPair (canonical A B) (flipPair (pair B A))

theorem braidP (A B : Sp.{u}) (a b : ℕ) x y :
    (braid A B).level _ (p A B a b x y) = (day B A).val.act (sw b a) (p B A b a y x) :=
  liftP (canonical A B) (flipPair (pair B A)) _ _ _ _

theorem braidSq (A B : Sp.{u}) :
    (show day A B ⟶ day B A from braid A B) ≫ braid B A = 𝟙 _ := by
  apply extDay; intro a b x y
  change (braid B A).level _ ((braid A B).level _ (p A B a b x y)) = p A B a b x y
  rw [braidP,Map.natural,braidP,← (day A B).property.composition,swSw,(day A B).property.identity]

def braiding (A B : Sp.{u}) : day A B ≅ day B A :=
  ⟨braid A B,braid B A,braidSq A B,braidSq B A⟩

def tri (A B C : Sp.{u}) (a b c : ℕ) (x : A.val.level a) (y : B.val.level b)
    (z : C.val.level c) :=
  (day A (day B C)).val.act (re a b c) (p A (day B C) a (b+c) x (p B C b c y z))

theorem triNat {e f : ℕ} (A B C : Sp.{u}) (i : J a b) (j : J c d) (k : J e f) x y z :
    tri A B C b d f (A.val.act i x) (B.val.act j y) (C.val.act k z) =
      (day A (day B C)).val.act (directSum (directSum i j) k) (tri A B C a c e x y z) := by
  unfold tri
  rw [pNat,pNat,← (day A (day B C)).property.composition,reNat,
    (day A (day B C)).property.composition]

theorem pLeft (A B : Sp.{u}) (a b : ℕ) y :
    p A B a b (A.val.level a).point y = ((day A B).val.level _).point :=
  (pair A B).left a b y
theorem pRight (A B : Sp.{u}) (a b : ℕ) x :
    p A B a b x (B.val.level b).point = ((day A B).val.level _).point :=
  (pair A B).right a b x

theorem pC {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (A B : Sp.{u}) {x : T → A.val.level a} {y : T → B.val.level b}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => p A B a b (x z) (y z)) :=
  ((pair A B).cont a b).comp
    (@intoK.{u} T (A.val.level a × B.val.level b) _ instTopologicalSpaceProd _ _ (hx.prodMk hy))

def triSection (A B C : Sp.{u}) (a b : ℕ) (x : A.val.level a) (y : B.val.level b) :
    SectionMap (a+b) C (day A (day B C)) where
  app c := ⟨⟨tri A B C a b c x y,by
    let := (C.property.convenient c).1
    exact ((day A (day B C)).property.continuous _ _).comp
      (continuous_const.prodMk (pC A (day B C) (continuous_const (y := x))
        (pC B C (continuous_const (y := y)) continuous_id)))⟩,by
      change tri A B C a b c x y (C.val.level c).point = _
      unfold tri
      rw [pRight,pRight,(day A (day B C)).property.based]⟩
  comm := by
    intro m n j z
    change tri A B C a b n x y (C.val.act j z) = (day A (day B C)).val.act _ (tri A B C a b m x y z)
    simpa only [A.property.identity,B.property.identity,dsUnit] using
      triNat A B C (unit a) (unit b) j x y z

def triPair (A B C : Sp.{u}) : Pairing A B (obj (internal C (day A (day B C)))) where
  pair := triSection A B C
  cont a b := by
    let := @compactlyGenerated_kification.{u} (A.val.level a × B.val.level b) instTopologicalSpaceProd
    let P := Spaces.product (A.val.level a) (B.val.level b)
    have : UCompactlyGeneratedSpace.{u} P :=
      @compactlyGenerated_kification.{u} (A.val.level a × B.val.level b) instTopologicalSpaceProd
    have hp : Continuous (X := P) (fun p => ((p.1,p.2) : A.val.level a × B.val.level b)) :=
      @continuous_from_kification_id.{u} (A.val.level a × B.val.level b) instTopologicalSpaceProd
    apply (intoEnd (fun z : P => triSection A B C a b z.1 z.2)).mpr
    intro c
    apply continuous_from_compactlyGenerated
    intro T g
    let : UCompactlyGeneratedSpace.{u} T := inferInstance
    have h := hp.comp g.continuous.fst
    exact ((day A (day B C)).property.continuous _ _).comp
      (continuous_const.prodMk (pC A (day B C) h.fst (pC B C h.snd g.continuous.snd)))
  left a b y := by
    apply sectionExt; intro c z
    change tri A B C a b c _ y z = ((day A (day B C)).val.level _).point
    unfold tri; rw [pLeft,(day A (day B C)).property.based]
  right a b x := by
    apply sectionExt; intro c z
    change tri A B C a b c x _ z = ((day A (day B C)).val.level _).point
    unfold tri; rw [pLeft,pRight,(day A (day B C)).property.based]
  nat := by
    intro a b m n i j x y
    apply sectionExt; intro c z
    have e := triNat A B C i j (unit c) x y z
    rw [C.property.identity] at e
    exact e

def assocF (A B C : Sp.{u}) : Map (day (day A B) C) (day A (day B C)) :=
  liftPair (canonical _ _) (uncurry (internal _ _) (liftPair (canonical A B) (triPair A B C)))

theorem assocP (A B C : Sp.{u}) (a b c : ℕ) x y z :
    (assocF A B C).level _ (p (day A B) C _ c (p A B a b x y) z) =
      (day A (day B C)).val.act (re a b c) (p A (day B C) a _ x (p B C b c y z)) := by
  refine (liftP (canonical _ _) (uncurry (internal _ _) (liftPair (canonical A B)
    (triPair A B C))) _ c (p A B a b x y) z).trans ?_
  exact congrArg (fun s : SectionMap (a+b) C (day A (day B C)) => s.app c z)
    (liftP (canonical A B) (triPair A B C) a b x y)

def thenMap (f : Map A B) (g : Map B C) : Map A C := (show A ⟶ B from f) ≫ g
theorem thenP (f : Map A B) (g : Map B C) (n : ℕ) x :
    (thenMap f g).level n x = g.level n (f.level n x) := rfl

def assocG (A B C : Sp.{u}) : Map (day A (day B C)) (day (day A B) C) :=
  thenMap (braid A (day B C)) (thenMap (assocF B C A)
    (thenMap (braid B (day C A)) (thenMap (assocF C A B) (braid C (day A B)))))

theorem assocInvP (A B C : Sp.{u}) (a b c : ℕ) x y z :
    (assocG A B C).level _ (p A (day B C) a _ x (p B C b c y z)) =
      (day (day A B) C).val.act (un a b c) (p (day A B) C _ c (p A B a b x y) z) := by
  simp only [assocG,thenP,braidP,Map.natural,assocP,← (day (day A B) C).property.composition]
  simp only [compose_assoc]
  congr 1
  apply jext; intro w
  obtain ⟨w,z,rfl⟩ := decomp w
  obtain ⟨x,y,rfl⟩ := decomp w
  exact ⟨_,(sSw (joinV x y) z).comp ((sRe z x y).comp ((sSw (joinV z x) y).comp
    ((sRe y z x).comp (sSw _ _)))),sUn x y z⟩

theorem generate (A B : Sp.{u}) {n} (z : (day A B).val.level n) :
    ∃ (a b : ℕ) (j : J (a+b) n), ∃ x y, z = (day A B).val.act j (p A B a b x y) := by
  obtain ⟨a,b,k,x,y,rfl⟩ := onto (canonical A B) z
  exact ⟨a,b,k,x,y,(actP (canonical A B) k x y).symm⟩

theorem extL {f g : Map (day (day A B) C) D}
    (e : ∀ a b c x y z, f.level _ (p (day A B) C _ c (p A B a b x y) z) =
      g.level _ (p (day A B) C _ c (p A B a b x y) z)) : f = g := by
  apply extDay; intro m c w z
  obtain ⟨a,b,k,x,y,rfl⟩ := generate A B w
  rw [pL,Map.natural,Map.natural,e]

theorem extR {f g : Map (day A (day B C)) D}
    (e : ∀ a b c x y z, f.level _ (p A (day B C) a _ x (p B C b c y z)) =
      g.level _ (p A (day B C) a _ x (p B C b c y z))) : f = g := by
  apply extDay; intro a n x w
  obtain ⟨b,c,k,y,z,rfl⟩ := generate B C w
  rw [pR,Map.natural,Map.natural,e]

theorem reUn (a b c : ℕ) : compose (re a b c) (un a b c) = unit _ := by
  apply jext; intro w
  obtain ⟨w,z,rfl⟩ := decomp w
  obtain ⟨x,y,rfl⟩ := decomp w
  exact ⟨_,(sUn x y z).comp (sRe _ _ _),sUnit _⟩
theorem unRe (a b c : ℕ) : compose (un a b c) (re a b c) = unit _ := by
  apply jext; intro w
  obtain ⟨x,w,rfl⟩ := decomp w
  obtain ⟨y,z,rfl⟩ := decomp w
  exact ⟨_,(sRe x y z).comp (sUn _ _ _),sUnit _⟩

theorem composeAct (A : Sp.{u}) (i : J a b) (j : J b c) x :
    A.val.act j (A.val.act i x) = A.val.act (compose j i) x :=
  (A.property.composition j i x).symm

def assocIso (A B C : Sp.{u}) : day (day A B) C ≅ day A (day B C) where
  hom := assocF A B C
  inv := assocG A B C
  hom_inv_id := by
    change thenMap (assocF A B C) (assocG A B C) = one _
    apply extL; intro a b c x y z
    rw [thenP,assocP,Map.natural,assocInvP,composeAct,reUn,oneP]
    exact (day (day A B) C).property.identity _ _
  inv_hom_id := by
    change thenMap (assocG A B C) (assocF A B C) = one _
    apply extR; intro a b c x y z
    rw [thenP,assocInvP,Map.natural,assocP,composeAct,unRe,oneP]
    exact (day A (day B C)).property.identity _ _

def sphereD : Diagram.{u} where
  level := homSpace 0
  act j x := ⟨compose j x.down⟩

def sphere : Sp.{u} := ⟨sphereD,{
  convenient n := ⟨inferInstanceAs (UCompactlyGeneratedSpace.{u} (ULift.{u} (J 0 n))),
    weakHausdorff_of_t2 (A := ULift.{u} (J 0 n))⟩
  continuous m n := Homeomorph.ulift.symm.continuous.comp
    (compC.comp (continuous_fst.prodMk (Homeomorph.ulift.continuous.comp continuous_snd)))
  infinity _ _ x := congrArg ULift.up (infty_compose x.down)
  based j := congrArg ULift.up (compose_infty j)
  identity _ x := congrArg ULift.up (unit_compose x.down)
  composition j i x := congrArg ULift.up (compose_assoc j i x.down).symm }⟩

def tip : sphere.{u}.val.level 0 := ⟨unit 0⟩
theorem tipGen {n} (z : sphere.{u}.val.level n) : ∃ i : J 0 n, z = sphere.val.act i tip := by
  obtain ⟨i⟩ := z
  exact ⟨i,congrArg ULift.up (compose_unit i).symm⟩

def rhoPair (A : Sp.{u}) : Pairing A sphere A where
  pair a _ x y := A.val.act (directSum (unit a) y.down) x
  cont a b := by
    have h : Continuous (X := Spaces.product (A.val.level a) (sphere.{u}.val.level b))
        (fun z => ((z.1,z.2) : A.val.level a × sphere.{u}.val.level b)) :=
      @continuous_from_kification_id.{u} (A.val.level a × sphere.{u}.val.level b) instTopologicalSpaceProd
    exact (A.property.continuous a (a+b)).comp
      ((dsC.comp (continuous_const.prodMk (Homeomorph.ulift.continuous.comp h.snd))).prodMk h.fst)
  left _ _ _ := A.property.based _
  right a b x := A.property.infinity a (a+b) x
  nat := by
    intro a b c d i j x y
    change A.val.act (directSum (unit c) (compose j y.down)) (A.val.act i x) = _
    rw [← A.property.composition,← A.property.composition,interchange,compose_unit,
      ← unit_compose i,← compose_unit (compose j y.down),← interchange,dsZero,compose_unit,unit_compose]

def rho (A : Sp.{u}) := liftPair (canonical A sphere) (rhoPair A)

theorem rhoP (A : Sp.{u}) (a : ℕ) x : (rho A).level (a+0) (p A sphere a 0 x tip) = x := by
  refine (liftP (canonical A sphere) (rhoPair A) a 0 x tip).trans ?_
  change A.val.act (directSum (unit a) (unit 0)) x = _
  rw [dsUnit,A.property.identity]

theorem extUnit {f g : Map (day A sphere) B}
    (h : ∀ a x, f.level a (p A sphere a 0 x tip) = g.level a (p A sphere a 0 x tip)) :
    f = g := by
  apply extDay; intro a b x z
  obtain ⟨i,rfl⟩ := tipGen z
  rw [pR,Map.natural,Map.natural]; exact congrArg _ (h a x)

def rhoInv (A : Sp.{u}) : Map A (day A sphere) where
  level a := ⟨⟨fun x => p A sphere a 0 x tip,by
    let := (A.property.convenient a).1
    exact pC A sphere continuous_id continuous_const⟩,pLeft _ _ _ _ _⟩
  natural := by
    intro m n i x
    have h := pL A sphere i 0 x tip
    rw [dsZero] at h
    exact h

def rightIso (A : Sp.{u}) : day A sphere ≅ A where
  hom := rho A
  inv := rhoInv A
  hom_inv_id := by
    change thenMap (rho A) (rhoInv A) = one _
    apply extUnit; intro a x
    exact congrArg ((rhoInv A).level a) (rhoP A a x)
  inv_hom_id := Map.ext (funext fun a => BasedMap.ext (rhoP A a))

def leftIso (A : Sp.{u}) := (braiding sphere A).trans (rightIso A)

theorem lambdaP (A : Sp.{u}) (a : ℕ) x :
    (thenMap (braid sphere A) (rho A)).level _ (p sphere A 0 a tip x) =
      A.val.act (sw a 0) x := by
  rw [thenP,braidP,Map.natural]; exact congrArg _ (rhoP A a x)

theorem pent (A B C D : Sp.{u}) :
    thenMap (mul (assocF A B C) (one D))
      (thenMap (assocF A (day B C) D) (mul (one A) (assocF B C D))) =
    thenMap (assocF (day A B) C D) (assocF A B (day C D)) := by
  apply extL; intro m c d v z w
  obtain ⟨a,b,i,x,y,rfl⟩ := generate A B v
  rw [pL,pL,Map.natural,Map.natural]
  apply congrArg
  simp only [thenP,mulP,oneP,assocP,pL,pR,Map.natural,composeAct]
  congr 1
  apply jext; intro t
  obtain ⟨x,t,rfl⟩ := decomp t
  obtain ⟨y,t,rfl⟩ := decomp t
  obtain ⟨z,w,rfl⟩ := decomp t
  exact ⟨_,(((sUnit x).ds (sRe y z w)).comp (sRe x (joinV y z) w)).comp
    ((sRe x y z).ds (sUnit w)),(sRe x y (joinV z w)).comp (sRe (joinV x y) z w)⟩

theorem hexF (A B C : Sp.{u}) :
    thenMap (assocF A B C) (thenMap (braid A (day B C)) (assocF B C A)) =
    thenMap (mul (braid A B) (one C))
      (thenMap (assocF B A C) (mul (one B) (braid A C))) := by
  apply extL; intro a b c x y z
  simp only [thenP,mulP,oneP,assocP,braidP,pL,pR,Map.natural,composeAct]
  congr 1
  apply jext; intro t
  obtain ⟨y,t,rfl⟩ := decomp t
  obtain ⟨z,x,rfl⟩ := decomp t
  exact ⟨_,((sRe y z x).comp (sSw _ _)).comp (sRe _ _ _),
    (((sUnit y).ds (sSw z x)).comp (sRe _ _ _)).comp ((sSw _ _).ds (sUnit _))⟩

theorem hexG (A B C : Sp.{u}) :
    thenMap (assocG A B C) (thenMap (braid (day A B) C) (assocG C A B)) =
    thenMap (mul (one A) (braid B C))
      (thenMap (assocG A C B) (mul (braid A C) (one B))) := by
  apply extR; intro a b c x y z
  simp only [thenP,mulP,oneP,assocInvP,braidP,pL,pR,Map.natural,composeAct]
  congr 1
  apply jext; intro t
  obtain ⟨t,y,rfl⟩ := decomp t
  obtain ⟨z,x,rfl⟩ := decomp t
  exact ⟨_,((sUn z x y).comp (sSw _ _)).comp (sUn _ _ _),
    (((sSw z x).ds (sUnit y)).comp (sUn _ _ _)).comp ((sUnit _).ds (sSw _ _))⟩

theorem triangleJ (a b : ℕ) :
    compose (re a 0 b) (directSum (unit a) (sw b 0)) = unit (a+b) := by
  apply jext; intro t
  obtain ⟨x,y,rfl⟩ := decomp t
  have hx : joinV x (0 : V 0) = x := joinZero _ _
  have hy : joinV y (0 : V 0) = y := joinZero _ _
  have h := ((sUnit x).ds (sSw y (0 : V 0))).comp (sRe _ _ _)
  rw [hx,hy] at h
  exact ⟨_,h,sUnit _⟩

theorem triangleD (A B : Sp.{u}) :
    thenMap (assocF A sphere B) (mul (one A) (thenMap (braid sphere B) (rho B))) =
    mul (rho A) (one B) := by
  apply extL; intro a b c x y z
  obtain ⟨j,rfl⟩ := tipGen y
  rw [pR,pL,Map.natural,Map.natural]
  apply congrArg
  erw [thenP,assocP,Map.natural,mulP,lambdaP,oneP,pR,composeAct,triangleJ,
    (day A B).property.identity,mulP,rhoP,oneP] <;> rfl

theorem assocNat {X Y Z : Sp.{u}} (f : Map A X) (g : Map B Y) (k : Map C Z) :
    thenMap (mul (mul f g) k) (assocF X Y Z) =
      thenMap (assocF A B C) (mul f (mul g k)) := by
  apply extL; intro a b c x y z
  rw [thenP,thenP,mulP,mulP,assocP,assocP,Map.natural,mulP,mulP]

theorem braidNat (f : Map A B) (g : Map C D) :
    thenMap (mul f g) (braid B D) = thenMap (braid A C) (mul g f) := by
  apply extDay; intro a b x y
  rw [thenP,thenP,mulP,braidP,braidP,Map.natural,mulP]

theorem rhoNat (f : Map A B) :
    thenMap (mul f (one sphere)) (rho B) = thenMap (rho A) f := by
  apply extUnit; intro a x
  erw [thenP,thenP,mulP,oneP]
  exact (rhoP B a _).trans (congrArg (f.level a) (rhoP A a x)).symm

theorem lambdaNat (f : Map A B) :
    thenMap (mul (one sphere) f) (thenMap (braid sphere B) (rho B)) =
      thenMap (thenMap (braid sphere A) (rho A)) f := by
  apply extDay; intro a b y x
  obtain ⟨j,rfl⟩ := tipGen y
  rw [pL,Map.natural,Map.natural]
  apply congrArg
  rw [thenP,mulP,oneP,lambdaP,thenP,lambdaP,Map.natural]
  rfl

@[instance_reducible] def mon : MonoidalCategory Sp.{u} where
  tensorObj := day
  tensorHom f g := mul f g
  whiskerLeft X {_ _} g := mul (one X) g
  whiskerRight f Y := mul f (one Y)
  tensorUnit := sphere
  associator := assocIso
  leftUnitor := leftIso
  rightUnitor := rightIso
  tensorHom_def := by
    intro A B C D f g
    exact (mulComp (show Map A B from f) (one C) (one B) (show Map C D from g)).symm
  id_tensorHom_id := mulId
  tensorHom_comp_tensorHom f g h i := mulComp f g h i
  whiskerLeft_id := mulId
  id_whiskerRight := mulId
  associator_naturality f g h := assocNat f g h
  leftUnitor_naturality f := lambdaNat f
  rightUnitor_naturality f := rhoNat f
  pentagon := pent
  triangle := triangleD

local instance : MonoidalCategory Sp.{u} := mon

@[instance_reducible] def sym : SymmetricCategory Sp.{u} where
  braiding := braiding
  braiding_naturality_right X {_ _} f := braidNat (one X) f
  braiding_naturality_left f Z := braidNat f (one Z)
  hexagon_forward := hexF
  hexagon_reverse := hexG
  symmetry := braidSq

theorem adjFormula (B : Sp.{u}) : (adj B).homEquiv = homE B := by
  unfold adj Adjunction.adjunctionOfEquivRight
  erw [Adjunction.mkOfHomEquiv_homEquiv]
  try rfl

theorem unitReal (x : V a) :
    realizes (sw a 0) x (joinV (0 : V 0) x) ∧ realizes (unit a) x (joinV x (0 : V 0)) := by
  have h := swReal x (0 : V 0)
  have hx : joinV x (0 : V 0) = x := joinZero _ _
  rw [hx] at h ⊢
  exact ⟨h,_,rfl,rfl,rfl⟩

set_option maxHeartbeats 800000 in
theorem coherent : ConvolutionSpec.coherent.{u} := by
  refine ⟨mon,sym,canonical,fun _ => Homeomorph.refl _,fun _ => rfl,fun _ _ _ _ => rfl,
    fun _ _ _ _ f g => mulP f g,?_,?_,?_,?_⟩
  · exact fun a b c => ⟨re a b c,reReal,fun A B C => assocP A B C a b c⟩
  · exact fun a b => ⟨sw b a,swReal,fun A B => braidP A B a b⟩
  · exact fun a => ⟨sw a 0,unit a,unitReal,fun A x =>
      ⟨lambdaP A a x,(rhoP A a x).trans (A.property.identity a x).symm⟩⟩
  · intro B
    refine ⟨rightF B,adj B,internal B,fun _ => Iso.refl _,?_⟩
    intro A C f a b x y
    exact congrArg (fun e : ∀ X Y, ((byRight B).obj X ⟶ Y) ≃ (X ⟶ (rightF B).obj Y) =>
      (show SectionMap a B C from (show Map A ((rightF B).obj C) from e A C f).level a x).app b y)
      (adjFormula B)

end IndexGeometry.TOP05.Convolution
