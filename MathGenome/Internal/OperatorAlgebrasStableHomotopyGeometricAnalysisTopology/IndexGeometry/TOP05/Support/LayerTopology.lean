import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LayerTopology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LayerEvaluation

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval MonObj RealInnerProductSpace
namespace IndexGeometry.TOP05.StrictBordismLocalization.Extension
open OrthogonalSpec ConvolutionSpec IndexGeometry.TOP05.Sequential StructuredBordismSpec
open StableConesSpec Attachment Topology TopologicalSpace SpaceBridge
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Plot
variable {S : Submonoid ℤ} {A : Sp.{0}} {a b n k l : ℕ}
    {B C : Type} [TopologicalSpace B] [TopologicalSpace C]

/-- Families of a fixed word shape, with continuous parameters. The two
letter constructors use the two summands before the cylinder quotient. -/
inductive Family (B : Type) [TopologicalSpace B] (A : Sp.{0}) (S : Submonoid ℤ) :
    ∀ {n}, ℕ → (B → Word A S n) → Prop
  | old {n : ℕ} (x : B → A.val.level n) (cx : Continuous x) : Family B A S 0 (fun z => .old (x z))
  | trackF (q : ℕ) (hq : (q : ℤ) ∈ S) (t : B → I) (x : B → K)
      (ct : Continuous t) (cx : Continuous x) :
      Family B A S 1 (fun z => .letter q hq (track q (t z) (x z)))
  | tipF (q : ℕ) (hq : (q : ℤ) ∈ S) (x : B → K) (cx : Continuous x) :
      Family B A S 1 (fun z => .letter q hq (tip q (x z)))
  | moveF {a b k : ℕ} {w : B → Word A S a} (i : B → J a b) (ci : Continuous i)
      (hw : Family B A S k w) : Family B A S k (fun z => .move (i z) (w z))
  | mulF {a b k l : ℕ} {w : B → Word A S a} {v : B → Word A S b}
      (hw : Family B A S k w) (hv : Family B A S l v) :
      Family B A S (k+l) (fun z => .mul (w z) (v z))

variable {w : B → Word A S n}
lemma Family.pre (hw : Family B A S k w) (g : C → B) (hg : Continuous g) :
    Family C A S k (fun z => w (g z)) := by
  induction hw with
  | old _ c => exact .old _ (c.comp hg)
  | trackF _ _ _ _ c e => exact .trackF _ _ _ _ (c.comp hg) (e.comp hg)
  | tipF _ _ _ c => exact .tipF _ _ _ (c.comp hg)
  | moveF _ c _ ih => exact .moveF _ (c.comp hg) ih
  | mulF _ _ ih jh => exact .mulF ih jh

lemma Family.len (hw : Family B A S k w) (z : B) : weight (w z) = k := by
  induction hw <;> simp_all only [weight]

open private intoK expLaw from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    [MonObj A] (G : FilteredFree d s A S)

lemma Family.cont [CompactSpace B] [T2Space B] (hw : Family B A S k w) :
    Continuous (fun z => interpret d G.model (w z)) := by
  induction hw with
  | old x c => exact ((show Map _ _ from G.model.k).level _).hom.continuous.comp c
  | trackF q hq t x ct cx => exact (G.model.attach q hq).hom.continuous.comp (continuous_quot_mk.comp (continuous_inl.comp (ct.prodMk cx)))
  | tipF q hq x cx => exact (G.model.attach q hq).hom.continuous.comp ((tip q).hom.continuous.comp cx)
  | moveF i c _ ih => exact (G.model.X.property.continuous _ _).comp (c.prodMk ih)
  | @mulF a b _ _ _ _ _ _ ih jh =>
    exact ((products d G.model).cont a b).comp
      (@intoK.{0} B (G.model.X.val.level a × G.model.X.val.level b) _
        instTopologicalSpaceProd _ _ (ih.prodMk jh))

/-- Final topology for evaluation on compact Hausdorff parameter spaces.
The underlying set and the algebraic operations stay unchanged. -/
def finer (n : ℕ) : BasedSpace.{0} :=
  letI : TopologicalSpace (G.model.X.val.level n) := {
    IsOpen := fun U => ∀ (B : CompHaus.{0}) (k : ℕ) (w : B → Word A S n),
      Family B A S k w → IsOpen ((fun z => interpret d G.model (w z)) ⁻¹' U)
    isOpen_univ := fun _ _ _ _ => isOpen_univ
    isOpen_inter := fun _ _ h g B k w hw => (h B k w hw).inter (g B k w hw)
    isOpen_sUnion := by
      intro U h B k w hw
      rw [Set.preimage_sUnion]
      exact isOpen_biUnion fun u hu => h u hu B k w hw }
  based (G.model.X.val.level n) (G.model.X.val.level n).point

def forgetF (n : ℕ) : finer G n → G.model.X.val.level n := id
def plot (w : B → Word A S n) : B → finer G n := fun z => interpret d G.model (w z)

lemma out {Z : Type} [TopologicalSpace Z] {f : finer G n → Z}
    (h : ∀ (B : CompHaus.{0}) (k : ℕ) (w : B → Word A S n), Family B A S k w →
      Continuous (fun z => f (plot G w z))) : Continuous f :=
  continuous_def.mpr fun _ hu B k w hw => hu.preimage (h B k w hw)

lemma plotC [CompactSpace B] [T2Space B] (hw : Family B A S k w) :
    Continuous (plot G w) :=
  continuous_def.mpr fun _ hu => hu (CompHaus.of B) k w hw

lemma forgetC (n : ℕ) : Continuous (forgetF G n) :=
  out G fun _ _ _ hw => hw.cont G

lemma good (n : ℕ) : IsCGWH (finer G n) := by
  constructor
  · apply uCompactlyGeneratedSpace_of_isOpen
    intro U h B k w hw
    exact h B ⟨_,plotC G hw⟩
  · intro L f g
    exact (G.model.X.property.convenient n).2 L
      ⟨_,(forgetC G n).comp f.continuous⟩ ⟨_,(forgetC G n).comp g.continuous⟩

lemma constant (w : Word A S n) : Family B A S (weight w) (fun _ => w) := by
  induction w with
  | old x => exact .old _ continuous_const
  | letter q hq y =>
    obtain ⟨⟨t,x⟩|x⟩ := y
    · exact .trackF q hq (fun _ => t) (fun _ => x) continuous_const continuous_const
    · exact .tipF q hq (fun _ => x) continuous_const
  | move i w ih => exact .moveF _ continuous_const ih
  | mul _ _ ih jh => exact .mulF ih jh

variable (h : Coherent d s)
include h
lemma cover (x : finer G n) : ∃ w : Word A S n, interpret d G.model w = forgetF G n x := by
  letI := ring A S h
  let f := (G.initial (free A S h)).exists.choose
  obtain ⟨hf,ho,ha⟩ := (G.initial (free A S h)).exists.choose_spec
  letI : IsMonHom (pr d G.model) := projection_strict G.model h
  have eq : f ≫ pr d G.model = 𝟙 G.model.X := by
    apply (G.initial G.model).unique
    · refine ⟨inferInstance,?_,?_⟩
      · rw [← Category.assoc,show G.model.k ≫ f = _ from ho]
        exact incl_pr d G.model
      · intro q hq
        apply BasedMap.ext
        intro y
        exact congrArg (ev d G.model 1) (congrArg (fun u : BasedMap (Y q) _ => u y) (ha q hq))
    · exact ⟨inferInstance,Category.comp_id _,fun _ _ => rfl⟩
  have e := congrArg (fun u : G.model.X ⟶ G.model.X =>
    (show Map _ _ from u).level n (forgetF G n x)) eq
  change ev d G.model n ((show Map _ _ from f).level n (forgetF G n x)) = _ at e
  generalize (show Map _ _ from f).level n (forgetF G n x) = y at e
  obtain ⟨w⟩ := y
  exact ⟨w,e⟩

lemma outProd [CompactSpace B] [T2Space B] {Z : Type} [TopologicalSpace Z]
    {f : B × finer G n → Z}
    (hh : ∀ (L : CompHaus.{0}) (k : ℕ) (w : L → Word A S n), Family L A S k w →
      Continuous (fun z : B × L => f (z.1,plot G w z.2))) : Continuous f := by
  let g (x : finer G n) : C(B,Z) := ⟨fun b => f (b,x),by
    obtain ⟨u,hu⟩ := cover G h x
    have e : plot G (fun _ : Unit => u) () = x := hu
    rw [← e]
    exact (hh (CompHaus.of Unit) _ _ (constant u)).comp
      (continuous_id.prodMk (continuous_const (y := ())))⟩
  have cg : Continuous g := out G fun L k w hw =>
    ContinuousMap.continuous_of_continuous_uncurry _ ((hh L k w hw).comp continuous_swap)
  exact (cg.comp continuous_snd).eval continuous_fst

def diag : Diagram.{0} where
  level := finer G
  act := G.model.X.val.act

lemma validF : IsSpectrum (diag G) where
  convenient := good G
  continuous a b := by
    apply outProd G h
    intro L k w hw
    exact plotC G (.moveF _ continuous_fst (hw.pre Prod.snd continuous_snd))
  infinity := G.model.X.property.infinity
  based := G.model.X.property.based
  identity := G.model.X.property.identity
  composition := G.model.X.property.composition

def X (h : Coherent d s) : Sp.{0} := ⟨diag G,validF G h⟩
def back : Map (X G h) G.model.X where
  level n := ⟨⟨_,forgetC G n⟩,rfl⟩
  natural := fun _ _ => rfl

def oldMap : Map A (X G h) where
  level n := by
    letI := (A.property.convenient n).1
    refine ⟨⟨fun x => ((show Map _ _ from G.model.k).level n) x,?_⟩,
      ((show Map _ _ from G.model.k).level n).point_eq⟩
    apply continuous_from_uCompactlyGeneratedSpace
    intro L g
    exact plotC G (.old _ g.continuous)
  natural := (show Map _ _ from G.model.k).natural

def pairs : Pairing (X G h) (X G h) (X G h) where
  pair := (products d G.model).pair
  left := (products d G.model).left
  right := (products d G.model).right
  nat := (products d G.model).nat
  cont a b := by
    letI := (good G a).1
    letI := (good G b).1
    let g (x : finer G a) : C(finer G b,finer G (a+b)) :=
      ⟨fun y => (products d G.model).pair a b x y,by
        obtain ⟨u,hu⟩ := cover G h x
        have e : plot G (fun _ : Unit => u) () = x := hu
        rw [← e]
        apply out G
        intro L k w hw
        exact plotC G (.mulF (constant u) hw)⟩
    apply (expLaw g).mp
    apply out G
    intro L k w hw
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply outProd G h
    intro T j v hv
    exact plotC G (.mulF (hw.pre Prod.fst continuous_fst) (hv.pre Prod.snd continuous_snd))

abbrev π : X G h ⟶ G.model.X := back G h
abbrev incF : A ⟶ X G h := oldMap G h
abbrev multF : X G h ⊗ X G h ⟶ X G h := Convolution.liftPair (d _ _) (pairs G h)

lemma cancel {Z : Sp.{0}} {f g : Z ⟶ X G h} (e : f ≫ π G h = g ≫ π G h) : f = g := by
  apply Map.ext
  funext n
  apply BasedMap.ext
  intro x
  exact congrArg (fun u : Z ⟶ G.model.X => (show Map _ _ from u).level n x) e

lemma old_back : incF G h ≫ π G h = G.model.k := by
  apply Map.ext
  funext n
  apply BasedMap.ext
  intro x
  rfl

lemma mul_back : multF G h ≫ π G h = (π G h ⊗ₘ π G h) ≫ μ := by
  apply Convolution.extP (d _ _)
  intro a b x y
  change forgetF G _ ((Convolution.liftPair (d _ _) (pairs G h)).level _
    ((d _ _).p a b x y)) = (show Map _ _ from MonObj.mul (X := G.model.X)).level _
      ((show Map _ _ from (π G h ⊗ₘ π G h)).level _ ((d _ _).p a b x y))
  rw [Convolution.liftP,h.2.2.1 _ _ _ _ (back G h) (back G h)]
  rfl

open private leftLaw rightLaw assocLaw commLaw from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LocalizationFiltration
lemma unit_back : (η[A] ≫ incF G h) ≫ π G h = η[G.model.X] := by
  rw [Category.assoc,old_back,IsMonHom.one_hom]

@[instance_reducible] def algebra : MonObj (X G h) where
  one := η[A] ≫ incF G h
  mul := multF G h
  one_mul := cancel G h (leftLaw _ _ _ (unit_back G h) (mul_back G h))
  mul_one := cancel G h (rightLaw _ _ _ (unit_back G h) (mul_back G h))
  mul_assoc := cancel G h (assocLaw _ _ (mul_back G h))

def attachF (q : ℕ) (hq : (q : ℤ) ∈ S) : BasedMap (Y q) ((X G h).val.level 1) where
  hom := ⟨fun y => G.model.attach q hq y,by
    letI : T2Space Letter.B := inferInstanceAs (T2Space (ULift.{0} Bool))
    letI : CompactSpace Letter.B := inferInstanceAs (CompactSpace (ULift.{0} Bool))
    letI : T2Space K := JointGeometry.RelativeExcision.SuspensionPairs.suspension_t2 Letter.B
    letI : CompactSpace K := by
      change CompactSpace (suspension Letter.B)
      exact isQuotientMap_quot_mk.surjective.compactSpace continuous_quot_mk
    apply isQuotientMap_quot_mk.continuous_iff.mpr
    apply continuous_sum_dom.mpr
    exact ⟨plotC G (.trackF q hq _ _ continuous_fst continuous_snd),
      plotC G (.tipF q hq _ continuous_id)⟩⟩
  point_eq := (G.model.attach q hq).point_eq

def modelF : Model s A S where
  X := X G h
  mon := algebra G h
  comm := by
    letI := algebra G h
    exact ⟨cancel G h (commLaw (multF G h) _ (mul_back G h))⟩
  k := incF G h
  hom := by
    letI := algebra G h
    refine ⟨rfl,?_⟩
    change μ ≫ incF G h = (incF G h ⊗ₘ incF G h) ≫ multF G h
    apply cancel G h
    rw [Category.assoc,old_back,IsMonHom.mul_hom,Category.assoc,mul_back,
      tensorHom_comp_tensorHom_assoc,old_back]
  attach := attachF G h
  edge q hq := by
    apply BasedMap.ext
    intro y
    exact congrArg (fun f : BasedMap K (G.model.X.val.level 1) => f y) (G.model.edge q hq)

/-- The initial map into the refined model is the identity on points,
since its composite with the forgetful map preserves the generators. -/
lemma refineC (n : ℕ) : Continuous (show G.model.X.val.level n → finer G n from id) := by
  let f := (G.initial (modelF G h)).exists.choose
  obtain ⟨hf,ho,ha⟩ := (G.initial (modelF G h)).exists.choose_spec
  letI : IsMonHom (show (modelF G h).X ⟶ G.model.X from π G h) :=
    ⟨unit_back G h,mul_back G h⟩
  have eq : f ≫ π G h = 𝟙 G.model.X := by
    apply (G.initial G.model).unique
    · refine ⟨inferInstance,?_,?_⟩
      · rw [← Category.assoc,show G.model.k ≫ f = _ from ho]
        exact old_back G h
      · intro q hq
        apply BasedMap.ext
        intro y
        exact congrArg (fun u : BasedMap (Y q) _ => forgetF G 1 (u y)) (ha q hq)
    · exact ⟨inferInstance,Category.comp_id _,fun _ _ => rfl⟩
  apply ((show Map _ _ from f).level n).hom.continuous.congr
  intro x
  exact congrArg (fun u : G.model.X ⟶ G.model.X => (show Map _ _ from u).level n x) eq

lemma closed {U : Set (G.model.X.val.level n)}
    (hh : ∀ (L : CompHaus.{0}) (k : ℕ) (w : L → Word A S n), Family L A S k w →
      IsClosed ((fun z => interpret d G.model (w z)) ⁻¹' U)) : IsClosed U := by
  have c : IsClosed (forgetF G n ⁻¹' U) :=
    ⟨fun L k w hw => (hh L k w hw).isOpen_compl⟩
  exact c.preimage (refineC G h n)

open Factor (prod)
omit h in
def Peel (k : ℕ) (w : B → Word A S n) :=
  ∃ (q : ℕ) (hq : (q : ℤ) ∈ S) (y : B → Y q) (_ : Continuous y)
    (m l : ℕ) (v : B → Word A S m) (_ : Family B A S l v)
    (i : B → J (1+m) n) (_ : Continuous i), l + 1 = k ∧
    ∀ z, interpret d G.model (w z) =
      G.model.X.val.act (i z) ((prod d G.model.X).pair 1 m (G.model.attach q hq (y z))
        (interpret d G.model (v z)))

lemma peelLetter (q : ℕ) (hq : (q : ℤ) ∈ S) (y : B → Y q) (cy : Continuous y) :
    Peel G 1 (fun z => .letter q hq (y z)) := by
  refine ⟨q,hq,y,cy,0,0,_,.old (fun _ => generator s A) continuous_const,
    fun _ => unit 1,continuous_const,rfl,fun z => ?_⟩
  have e : interpret d G.model (.old (generator s A)) = generator s G.model.X :=
    congrArg (fun f : 𝟙_ Sp.{0} ⟶ G.model.X => (show Map _ _ from f).level 0
      (s 0 ⟨unit 0⟩)) (IsMonHom.one_hom G.model.k)
  rw [G.model.X.property.identity,e,Factor.right h]
  rfl

lemma peelMul {u : B → Word A S a} {v : B → Word A S b}
    (hu : Peel G k u) (hv : Family B A S l v) :
    Peel G (k+l) (fun z => .mul (u z) (v z)) := by
  obtain ⟨q,hq,y,cy,m,t,w,hw,i,ci,e,he⟩ := hu
  obtain ⟨j,_,hj⟩ := Factor.assoc h G.model.X 1 m b
  refine ⟨q,hq,y,cy,m+b,t+l,_,.mulF hw hv,fun z => compose (directSum (i z) (unit b)) j,
    Enriched.compC.comp ((Enriched.dsC.comp (ci.prodMk continuous_const)).prodMk continuous_const),
    by omega,fun z => ?_⟩
  let P := prod d G.model.X
  change P.pair a b (interpret d G.model (u z)) (interpret d G.model (v z)) = _
  have H := P.nat (i z) (unit b) (P.pair 1 m (G.model.attach q hq (y z))
    (interpret d G.model (w z))) (interpret d G.model (v z))
  rw [G.model.X.property.identity] at H
  rw [he,H,hj,G.model.X.property.composition]
  rfl

lemma peel (hw : Family B A S k w) (hk : 0 < k) : Peel G k w := by
  induction hw with
  | old => omega
  | trackF q hq t x ct cx => exact peelLetter G h q hq _ (continuous_quot_mk.comp (continuous_inl.comp (ct.prodMk cx)))
  | tipF q hq x cx => exact peelLetter G h q hq _ ((tip q).hom.continuous.comp cx)
  | moveF j cj _ ih =>
    obtain ⟨q,hq,y,cy,m,t,v,hv,i,ci,e,he⟩ := ih hk
    refine ⟨q,hq,y,cy,m,t,v,hv,fun z => compose (j z) (i z),
      Enriched.compC.comp (cj.prodMk ci),e,fun z => ?_⟩
    rw [interpret,he,G.model.X.property.composition]
  | @mulF a b k l u v hu hv iu iv =>
    by_cases e : 0 < k
    · exact peelMul G h (iu e) hv
    obtain ⟨q,hq,y,cy,m,t,w,hw,i,ci,eq,he⟩ := peelMul G h (iv (by omega)) hu
    obtain ⟨j,hj⟩ := Factor.swap h G.model.X a b
    refine ⟨q,hq,y,cy,m,t,w,hw,fun z => compose j (i z),
      Enriched.compC.comp (continuous_const.prodMk ci),by omega,fun z => ?_⟩
    change (prod d G.model.X).pair a b (interpret d G.model (u z)) (interpret d G.model (v z)) = _
    rw [hj,G.model.X.property.composition,← he]
    rfl

lemma zero [CompactSpace B] [T2Space B] (hw : Family B A S k w) (e : k = 0) :
    ∃ x : B → A.val.level n, Continuous x ∧
      ∀ z, (show Map _ _ from G.model.k).level n (x z) = interpret d G.model (w z) := by
  induction hw with
  | old x c => exact ⟨x,c,fun _ => rfl⟩
  | trackF | tipF => omega
  | moveF i ci _ ih =>
    obtain ⟨x,cx,ex⟩ := ih e
    refine ⟨fun z => A.val.act (i z) (x z),(A.property.continuous _ _).comp (ci.prodMk cx),?_⟩
    intro z
    rw [Map.natural,ex,interpret]
  | @mulF a b _ _ _ _ _ _ ih jh =>
    obtain ⟨x,cx,ex⟩ := ih (by omega)
    obtain ⟨y,cy,ey⟩ := jh (by omega)
    refine ⟨fun z => (prod d A).pair a b (x z) (y z),((prod d A).cont a b).comp
      (@intoK.{0} B (A.val.level a × A.val.level b) _ instTopologicalSpaceProd _ _
        (cx.prodMk cy)),fun z => ?_⟩
    exact (preservePair h G.model.k a b _ _).trans
      (congrArg₂ ((prod d G.model.X).pair a b) (ex z) (ey z))

open Normal (value assemble)
open Ordered (Den Labels)
lemma appendMap (k m : ℕ) :
    ∃ i : J (k+1+m) (1+(k+m)), ∀ (v : Fin k → Normal.Label S) (x : A.val.level m)
      (c : Normal.Label S),
      (prod d G.model.X).pair 1 (k+m) (G.model.attach _ c.1.property c.2)
        (value d G.model v x) =
      G.model.X.val.act i (value d G.model (Fin.snoc v c) x) := by
  obtain ⟨i,hs⟩ := Factor.swap h G.model.X 1 (k+m)
  obtain ⟨j,hj⟩ := Factor.swap h G.model.X m 1
  obtain ⟨t,_,ht⟩ := Factor.assoc h G.model.X k m 1
  refine ⟨compose i (compose t (compose (directSum (unit k) j) (Convolution.un k 1 m))),
    fun v x c => ?_⟩
  let P := prod d G.model.X
  let b := interpret d G.model (Normal.word s A k v)
  let y := G.model.attach _ c.1.property c.2
  let z := (show Map _ _ from G.model.k).level m x
  have H := P.nat (unit k) j b (P.pair 1 m y z)
  rw [G.model.X.property.identity] at H
  have e : value d G.model (Fin.snoc v c) x = P.pair (k+1) m (P.pair k 1 b y) z := by
    unfold value
    rw [Normal.word,Fin.init_snoc]
    exact congrArg (fun u : Normal.Label S =>
      P.pair (k+1) m (P.pair k 1 b (G.model.attach _ u.1.property u.2)) z)
      (Fin.snoc_last (α := fun _ : Fin (k+1) => Normal.Label S) c v)
  rw [e,hs]
  change G.model.X.val.act i (P.pair (k+m) 1 (P.pair k m b z) y) = _
  rw [ht,hj,H,Normal.reassoc h,G.model.X.property.composition,G.model.X.property.composition,
    G.model.X.property.composition]

omit h in
lemma snocLabels (q : Fin k → Den S) (y : B → Labels q) (cy : Continuous y)
    (a : Den S) (x : B → Y a.val) (cx : Continuous x) :
    ∃ (p : Fin (k+1) → Den S) (u : B → Labels p), Continuous u ∧
      ∀ z, assemble p (u z) = Fin.snoc (assemble q (y z)) (⟨a,x z⟩ : Normal.Label S) := by
  let v (z : B) : Fin (k+1) → Normal.Label S := Fin.snoc (assemble q (y z)) ⟨a,x z⟩
  let p : Fin (k+1) → Den S := Fin.snoc q a
  have lift (d e : Den S) (r : d = e) (f : B → Y e.val) (cf : Continuous f) :
      ∃ g : B → Y d.val, Continuous g ∧ ∀ z, (⟨d,g z⟩ : Normal.Label S) = ⟨e,f z⟩ := by
    subst d
    exact ⟨f,cf,fun _ => rfl⟩
  have ex (i : Fin (k+1)) : ∃ f : B → Y (p i).val, Continuous f ∧
      ∀ z, (⟨p i,f z⟩ : Normal.Label S) = v z i := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩|rfl
    · simp only [p,v,Fin.snoc_castSucc]
      exact lift _ (q j) (by simp) (fun z => y z j) ((continuous_apply j).comp cy)
    · simp only [p,v,Fin.snoc_last]
      exact lift _ a (by simp) x cx
  choose f cf ef using ex
  exact ⟨p,fun z i => f i z,continuous_pi cf,fun z => funext fun i => ef i z⟩

lemma form [CompactSpace B] [T2Space B] (hw : Family B A S k w) :
    ∃ (m : ℕ) (q : Fin k → Den S) (j : B → J (k+m) n) (y : B → Labels q)
      (x : B → A.val.level m), Continuous j ∧ Continuous y ∧ Continuous x ∧
      ∀ z, interpret d G.model (w z) = Normal.eval G q m n (j z,y z,x z) := by
  induction k generalizing n with
  | zero =>
    obtain ⟨x,cx,ex⟩ := zero G h hw rfl
    obtain ⟨i,hi⟩ := Factor.swap h G.model.X n 0
    refine ⟨n,(Fin.elim0 : Fin 0 → Den S),fun _ => i,fun _ j => Fin.elim0 j,x,continuous_const,continuous_const,
      cx,fun z => ?_⟩
    have e : interpret d G.model (.old (generator s A)) = generator s G.model.X :=
      congrArg (fun f : 𝟙_ Sp.{0} ⟶ G.model.X => (show Map _ _ from f).level 0
        (s 0 ⟨unit 0⟩)) (IsMonHom.one_hom G.model.k)
    simp only [Normal.eval,value,Normal.word,e,← hi,Factor.right h,ex]
  | succ k ih =>
    obtain ⟨q,hq,y,cy,a,l,v,hv,i,ci,e,he⟩ := peel G h hw (by omega)
    obtain rfl : l = k := by omega
    obtain ⟨m,p,j,u,x,cj,cu,cx,ev⟩ := ih hv
    obtain ⟨t,ht⟩ := appendMap G h l m
    obtain ⟨p',u',cu',eu⟩ := snocLabels p u cu ⟨q,hq⟩ y cy
    refine ⟨m,p',fun z => compose (i z) (compose (directSum (unit 1) (j z)) t),u',x,
      Enriched.compC.comp (ci.prodMk (Enriched.compC.comp
        ((Enriched.dsC.comp (continuous_const.prodMk cj)).prodMk continuous_const))),cu',cx,
      fun z => ?_⟩
    have H := (prod d G.model.X).nat (unit 1) (j z) (G.model.attach q hq (y z))
      (value d G.model (assemble p (u z)) (x z))
    rw [G.model.X.property.identity] at H
    rw [he,ev]
    simp only [Normal.eval,eu,H,ht (assemble p (u z)) (x z) ⟨⟨q,hq⟩,y z⟩,
      G.model.X.property.composition]

/-- On compact families, the exceptional faces can be tested by shorter families.
Off these faces the highest weight profile coordinate is positive. -/
lemma faces [CompactSpace B] [T2Space B] (hw : Family B A S k w) (T : Set B)
    (test : ∀ (L : Type) [TopologicalSpace L] [CompactSpace L] [T2Space L]
      (g : L → B), Continuous g → ∀ (j : ℕ), j < k → ∀ v : L → Word A S n,
      Family L A S j v → (∀ z, interpret d G.model (v z) = interpret d G.model (w (g z))) →
      IsClosed (g ⁻¹' T)) :
    ∃ E : Set B, IsClosed (E ∩ T) ∧ ∀ z, z ∉ E →
      ∃ p : Profile.T, 0 < p k ∧ interpret d (Profile.model G.model h) (w z) =
        smashPoint Profile.L _ p (interpret d G.model (w z)) := by
  induction hw with
  | old =>
    exact ⟨∅,by simp,fun _ _ => ⟨Profile.e,by simp [Profile.e],rfl⟩⟩
  | tipF =>
    exact ⟨∅,by simp,fun _ _ => ⟨Profile.atom 0,by simp [Profile.atom],rfl⟩⟩
  | trackF q hq t x ct cx =>
    let E := {z | t z = 1}
    have c : IsClosed E := isClosed_eq ct continuous_const
    letI := isCompact_iff_compactSpace.mp c.isCompact
    refine ⟨E,?_,fun z hz => ⟨Profile.atom (t z),?_,rfl⟩⟩
    · have cc := test E Subtype.val continuous_subtype_val 0 (by decide) _
        (.old (fun z : E => unitCircle s A (x z))
          ((unitCircle s A).hom.continuous.comp (cx.comp continuous_subtype_val))) (by
            intro z
            dsimp only
            rw [show t z.val = 1 from z.property]
            exact (congrArg (fun u : BasedMap K (G.model.X.val.level 1) => u (x z))
              (G.model.edge q hq)).symm)
      convert c.isClosedMap_subtype_val _ cc using 1
      ext z
      simp [E,and_comm]
    · simp only [Profile.atom,ite_true]
      exact lt_of_le_of_ne bot_le (fun e => hz (by
        have he := congrArg unitInterval.symm e
        simpa [E] using he.symm))
  | moveF i ci _ ih =>
    obtain ⟨E,c,p⟩ := ih (by
      intro L _ _ _ g cg j hj v hv ev
      apply test L g cg j hj _ (.moveF _ (ci.comp cg) hv)
      intro z
      rw [interpret,ev,interpret]
      rfl)
    refine ⟨E,c,fun z hz => ?_⟩
    obtain ⟨u,hu,e⟩ := p z hz
    refine ⟨u,hu,?_⟩
    rw [interpret,e,interpret]
    rfl
  | @mulF a b k l u v hu hv iu iv =>
    obtain ⟨E,c,p⟩ := iu (by
      intro L _ _ _ g cg j hj w hw ew
      apply test L g cg (j+l) (by omega) _ (.mulF hw (hv.pre g cg))
      intro z
      rw [interpret,ew,interpret])
    obtain ⟨F,f,q⟩ := iv (by
      intro L _ _ _ g cg j hj w hw ew
      apply test L g cg (k+j) (by omega) _ (.mulF (hu.pre g cg) hw)
      intro z
      rw [interpret,ew,interpret])
    refine ⟨E ∪ F,by rw [Set.union_inter_distrib_right]; exact c.union f,fun z hz => ?_⟩
    obtain ⟨r,hr,er⟩ := p z (fun e => hz (.inl e))
    obtain ⟨t,ht,et⟩ := q z (fun e => hz (.inr e))
    refine ⟨Profile.join r t,lt_of_lt_of_le (lt_min hr ht) (Profile.lower r t k l),?_⟩
    rw [interpret,er,et,interpret]
    change (Convolution.liftPair (d _ _) (Profile.pairs (products d G.model))).level _
      ((d _ _).p _ _ _ _) = _
    rw [Convolution.liftP]
    rfl

/-- Test closedness in the full algebra on the image of the saturated set.
For weights above the stage, a nonzero value in that image must lie on
an exceptional face, by uniqueness of its profile. -/
lemma closed_of_charts (r : ℕ) (U : Set (Factor.layer G r n))
    (test : ∀ (L : Type) [TopologicalSpace L] [CompactSpace L] [T2Space L] (m : ℕ)
      (q : Fin (r+1) → Den S) (f : L → Normal.Parameters A q m n), Continuous f →
      IsClosed ((Normal.raw G r q m n ∘ f) ⁻¹' U)) : IsClosed U := by
  let D := Set.range (embed G (r+1) n)
  let V := D ∩ (Factor.project G r ⁻¹' U)
  have core : ∀ (k : ℕ) (B : Type) [TopologicalSpace B] [CompactSpace B] [T2Space B]
      (w : B → Word A S n), Family B A S k w →
      IsClosed ((fun z => interpret d G.model (w z)) ⁻¹' V) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro B _ _ _ w hw
      let f := fun z => interpret d G.model (w z)
      have mem (j : ℕ) (hj : k ≤ j) (z : B) : f z ∈ Set.range (embed G j n) :=
        (G.image j n _).mpr ⟨w z,(hw.len z).le.trans hj,rfl⟩
      rcases lt_trichotomy k (r+1) with hk|hk|hk
      · have e : f ⁻¹' V = (fun _ : B => (Factor.layer G r n).point) ⁻¹' U := by
          ext z
          change (f z ∈ D ∧ Factor.project G r (f z) ∈ U) ↔ _
          rw [Factor.project_old G r (mem r (by omega) z),and_iff_right (mem _ hk.le z)]
          rfl
        change IsClosed (f ⁻¹' V)
        rw [e]
        by_cases hh : (Factor.layer G r n).point ∈ U <;> simp [Set.preimage,hh]
      · subst k
        obtain ⟨m,q,i,y,x,ci,cy,cx,he⟩ := form G h hw
        let g := fun z => (i z,y z,x z)
        have e : f ⁻¹' V = (Normal.raw G r q m n ∘ g) ⁻¹' U := by
          ext z
          change (f z ∈ D ∧ Factor.project G r (interpret d G.model (w z)) ∈ U) ↔ _
          rw [and_iff_right (mem _ le_rfl z),he]
          rfl
        exact e.symm ▸ test B m q g (ci.prodMk (cy.prodMk cx))
      · obtain ⟨E,c,p⟩ := faces G h hw (f ⁻¹' V) (by
          intro L _ _ _ g cg j hj v hv ev
          change IsClosed ((fun z => interpret d G.model (w (g z))) ⁻¹' V)
          simp_rw [← ev]
          exact ih j hj L v hv)
        let P := (G.model.X.val.level n).point
        have cp : IsClosed {z | f z = P} :=
          (G.model.X.property.convenient n).2 (CompHaus.of B)
            ⟨_,hw.cont G⟩ ⟨_,continuous_const⟩
        have cc : IsClosed ({z | f z = P} ∩ (f ⁻¹' V)) := by
          by_cases hp : P ∈ V
          · rwa [Set.inter_eq_self_of_subset_left (show {z | f z = P} ⊆ f ⁻¹' V from
              fun z hz => show f z ∈ V from (show f z = P from hz).symm ▸ hp)]
          · rw [show {z | f z = P} ∩ (f ⁻¹' V) = ∅ by
              ext z
              exact iff_of_false (fun hz => hp ((show f z = P from hz.1) ▸
                (show f z ∈ V from hz.2))) (by simp)]
            exact isClosed_empty
        have sub : f ⁻¹' V ⊆ E ∪ {z | f z = P} := by
          intro z hz
          by_contra hn
          obtain ⟨t,ht,et⟩ := p z (fun e => hn (.inl e))
          obtain ⟨x,ex⟩ := (show f z ∈ D from hz.1)
          obtain ⟨u,hu,bu,_⟩ := dataAt h G (r+1) x
          unfold Valid at hu
          rw [ex] at hu
          have e : t = u := mark_inj (x := f z) (fun e => hn (.inr e))
            (((lift_eval h G _ (w z)).trans et).symm.trans hu)
          rw [e,bu k hk] at ht
          exact lt_irrefl _ ht
        have cl := c.union cc
        rw [← Set.union_inter_distrib_right,Set.inter_eq_self_of_subset_right sub] at cl
        exact cl
  have cv : IsClosed V := closed G h fun L k w hw => core k L w hw
  apply isQuotientMap_quot_mk.isClosed_preimage.mp
  have e : Quot.mk _ ⁻¹' U = embed G (r+1) n ⁻¹' V := by
    ext z
    change Quot.mk _ z ∈ U ↔ embed G (r+1) n z ∈ D ∧
      Quot.mk _ (retract G (r+1) n (embed G (r+1) n z)) ∈ U
    rw [retract_embed,and_iff_right (show embed G (r+1) n z ∈ D from ⟨z,rfl⟩)]
  rw [e]
  exact cv.preimage (embed G (r+1) n).hom.continuous

omit h
section
omit [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}] [MonObj A]
open Convolution (fstV sndV decomp innerJoin sends sUnit)

abbrev Frame (a b : ℕ) := {j : Total a b // ‖j.vec‖ ≤ 0}
instance : CompactSpace (Frame a b) := isCompact_iff_compactSpace.mp (compact_disk 0)

/-- Put the translation into one new coordinate on the coefficient side.
The direction need only be chosen pointwise. -/
lemma translate {m : ℕ} (p : Total (k+m) n) (hp : p.vec ≠ 0) :
    ∃ (j : Frame (k+(m+1)) n) (t : J m (m+1)),
      OnePoint.some p = compose (.some j.val) (directSum (unit k) t) := by
  let u := ‖p.vec‖⁻¹ • p.vec
  have hu : ‖u‖ = 1 := by
    simp [u,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),hp]
  have orth (x : V (k+m)) : ⟪u,p.emb x⟫ = 0 := by
    unfold u
    rw [real_inner_smul_left,p.perp,mul_zero]
  let f (v : V (k+(m+1))) :=
    p.emb (joinV (fstV k (m+1) v) (fstV m 1 (sndV k (m+1) v))) +
      (sndV m 1 (sndV k (m+1) v)) 0 • u
  have hf : ∀ x y, ⟪f x,f y⟫ = ⟪x,y⟫ := by
    intro x y
    obtain ⟨a,x,rfl⟩ := decomp x
    obtain ⟨b,c,rfl⟩ := decomp x
    obtain ⟨d,y,rfl⟩ := decomp y
    obtain ⟨e,g,rfl⟩ := decomp y
    have orth' (x : V (k+m)) : ⟪p.emb x,u⟫ = 0 := (real_inner_comm _ _).trans (orth x)
    have eg : ⟪c,g⟫ = c 0 * g 0 := by simp [PiLp.inner_apply,mul_comm]
    simp [f,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      orth,orth',real_inner_self_eq_norm_sq,hu,innerJoin,eg,add_assoc,mul_comm]
  obtain ⟨j,ej,ez,_⟩ := Convolution.permReal f hf 0
  let v : V 1 := EuclideanSpace.single 0 ‖p.vec‖
  let t : Total m (m+1) := ⟨Layer.first m 1,joinV 0 v,by
    intro x
    change ⟪joinV (0 : V m) v,joinV x (0 : V 1)⟫ = 0
    simp [innerJoin]⟩
  refine ⟨⟨j,by simp [ez]⟩,.some t,?_⟩
  rw [← ej]
  apply Convolution.jext
  intro x
  obtain ⟨a,b,rfl⟩ := decomp x
  have st : sends (OnePoint.some t) b (joinV b v) := by
    refine ⟨_,rfl,?_⟩
    change joinV (0 : V m) v + joinV b (0 : V 1) = _
    unfold joinV
    rw [← map_add]
    congr 1
    apply WithLp.ofLp_injective
    simp
  refine ⟨_,Convolution.sSome p _,((sUnit a).ds st).comp ?_⟩
  have e : f (joinV a (joinV b v)) = p.vec + p.emb (joinV a b) := by
    have e : ‖p.vec‖ • u = p.vec := smul_inv_smul₀ (norm_ne_zero_iff.mpr hp) _
    simp [f,show v 0 = ‖p.vec‖ by simp [v],e,add_comm]
  rw [← e]
  exact Convolution.ofReal (Convolution.permReal f hf _)
end

variable {r m : ℕ}
lemma finiteC : Continuous (Layer.eval G r n) := by
  apply continuous_sigma
  intro m
  apply continuous_sigma
  intro q
  exact (Normal.raw_cont G r q m n).comp
    ((OnePoint.continuous_coe.comp continuous_fst).prodMk continuous_snd)

include h in
lemma onto (hr : r < n) : Function.Surjective (Layer.eval G r n) := by
  intro z
  by_cases hz : z = (Factor.layer G r n).point
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ n from hr)
    let q : Fin (r+1) → Den S := fun _ => ⟨1,by simpa using S.one_mem⟩
    let y : Labels q := fun _ => track 1 1 K.point
    let j : Total (r+1+0) (r+1+a) := ⟨Layer.first _ a,0,by simp⟩
    exact ⟨⟨0,q,j,y,(A.val.level 0).point⟩,(Normal.raw_edge G r q (OnePoint.some j) y _
      ⟨0,K.point,rfl⟩).trans hz.symm⟩
  obtain ⟨q,m,i,y,x,e⟩ := Normal.raw_cover h G r z hz
  exact ⟨⟨m,q,i,y,x⟩,e⟩

lemma balance (q : Fin (r+1) → Den S) (j : J (r+1+a) n) (t : J m a)
    (y : Labels q) (x : A.val.level m) :
    Normal.raw G r q m n (compose j (directSum (unit (r+1)) t),y,x) =
    Normal.raw G r q a n (j,y,A.val.act t x) := by
  apply congrArg (Factor.project G r)
  change G.model.X.val.act (compose j (directSum (unit (r+1)) t))
    (value d G.model (assemble q y) x) =
    G.model.X.val.act j (value d G.model (assemble q y) (A.val.act t x))
  unfold value
  rw [G.model.X.property.composition,← (prod d G.model.X).nat,G.model.X.property.identity,
    Map.natural]

variable (U : Set (Factor.layer G r n)) (cU : IsClosed (Layer.eval G r n ⁻¹' U))
    (q : Fin (r+1) → Den S) (f : B → Normal.Parameters A q m n)

/-- A compact witness for the frame and coefficient action allows projection
of closed sets without choosing the direction of translation continuously. -/
def locus (a : ℕ) : Set B :=
  {z | ∃ (j : Frame (r+1+a) n) (t : J m a),
     (f z).1 = compose (.some j.val) (directSum (unit (r+1)) t) ∧
     Normal.raw G r q m n (f z) ∈ U}

include cU in
lemma locus_closed [CompactSpace B] [T2Space B] (cf : Continuous f) (a : ℕ) :
    IsClosed (locus G U q f a) := by
  let D := B × Frame (r+1+a) n × J m a
  let g (z : D) : Layer.D A S r n :=
    ⟨a,q,z.2.1.val,(f z.1).2.1,A.val.act z.2.2 (f z.1).2.2⟩
  have cg : Continuous g := by
    unfold g
    refine continuous_sigmaMk.comp (continuous_sigmaMk.comp ?_)
    exact (continuous_subtype_val.comp continuous_snd.fst).prodMk
      ((cf.snd.fst.comp continuous_fst).prodMk ((A.property.continuous m a).comp
        (continuous_snd.snd.prodMk (cf.snd.snd.comp continuous_fst))))
  let T := {z : D | (f z.1).1 =
    compose (.some z.2.1.val) (directSum (unit (r+1)) z.2.2)}
  have ct : IsClosed T := isClosed_eq (cf.fst.comp continuous_fst)
    (Enriched.compC.comp ((OnePoint.continuous_coe.comp
      (continuous_subtype_val.comp continuous_snd.fst)).prodMk
        (Enriched.dsC.comp (continuous_const.prodMk continuous_snd.snd))))
  have e : locus G U q f a = Prod.fst '' (T ∩ g ⁻¹' (Layer.eval G r n ⁻¹' U)) := by
    have eq (z : B) (j : Frame (r+1+a) n) (t : J m a)
        (he : (f z).1 = compose (.some j.val) (directSum (unit (r+1)) t)) :
        Normal.raw G r q m n (f z) = Layer.eval G r n (g (z,j,t)) := by
      change Normal.raw G r q m n ((f z).1,(f z).2.1,(f z).2.2) = _
      rw [he]
      exact balance G q (.some j.val) t _ _
    ext z
    constructor
    · rintro ⟨j,t,he,hz⟩
      exact ⟨(z,j,t),⟨he,show Layer.eval G r n (g (z,j,t)) ∈ U from (eq z j t he) ▸ hz⟩,rfl⟩
    · rintro ⟨⟨z,j,t⟩,⟨he,hz⟩,rfl⟩
      exact ⟨j,t,he,(eq z j t he).symm ▸ (show Layer.eval G r n (g (z,j,t)) ∈ U from hz)⟩
  rw [e]
  exact ((ct.inter (cU.preimage cg)).isCompact.image continuous_fst).isClosed

include cU in
lemma chart_closed [CompactSpace B] [T2Space B] (cf : Continuous f) :
    IsClosed ((Normal.raw G r q m n ∘ f) ⁻¹' U) := by
  let P := (Factor.layer G r n).point
  let H := {z | (f z).1 = ∞ ∧ P ∈ U}
  have ch : IsClosed H := by
    by_cases hp : P ∈ U
    · simpa [H,hp] using (isClosed_eq cf.fst (continuous_const (y := ∞)))
    · simp [H,hp]
  have inf (z : B) (e : (f z).1 = ∞) : Normal.raw G r q m n (f z) = P := by
    unfold Normal.raw Normal.eval
    rw [e,G.model.X.property.infinity]
    exact Factor.project_old G r ⟨_,(embed G r n).point_eq⟩
  have e : (Normal.raw G r q m n ∘ f) ⁻¹' U =
      H ∪ locus G U q f m ∪ locus G U q f (m+1) := by
    ext z
    change Normal.raw G r q m n (f z) ∈ U ↔ _
    constructor
    · intro hz
      cases ei : (f z).1 using OnePoint.rec with
      | infty => exact .inl (.inl ⟨ei,inf z ei ▸ hz⟩)
      | coe i =>
        by_cases hi : i.vec = 0
        · exact .inl (.inr ⟨⟨i,by simp [hi]⟩,unit m,by rw [Convolution.dsUnit,compose_unit,ei],hz⟩)
        · obtain ⟨j,t,et⟩ := translate i hi
          exact .inr ⟨j,t,ei.trans et,hz⟩
    · rintro ((⟨ei,hp⟩|⟨_,_,_,hz⟩)|⟨_,_,_,hz⟩)
      · rw [inf z ei]
        exact hp
      · exact hz
      · exact hz
  rw [e]
  exact (ch.union (locus_closed G U cU q f cf m)).union (locus_closed G U cU q f cf (m+1))

end Plot

theorem layerFinal [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (h : Coherent d s) (A : Sp.{0}) [MonObj A] [IsCommMonObj A]
    (p : ℕ) (hp : p.Prime)
    (G : FilteredFree d s A (LocalizationSpec.away p hp)) (r n : ℕ)
    (hr : r < n) : Layer.Final G r n := by
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨Plot.onto G h hr,fun U => ⟨fun c => c.preimage (Plot.finiteC G),fun c => ?_⟩⟩
  apply Plot.closed_of_charts G h r U
  intro B _ _ _ m q f cf
  exact Plot.chart_closed G U c q f cf

end IndexGeometry.TOP05.StrictBordismLocalization.Extension
