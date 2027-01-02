import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSectionModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreThomTower

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP08.FilteredPairing
open ThomFamily FibreEvaluationSpec SectionModel FibreCone SectionDegree
universe u
variable {X : TopCat.{u}} {D E F : Sectioned X} (O : Operations.{u})
  (P : Precomposition O)

abbrev R (D : Sectioned X) := atPt D.reduced

def reduce (f : Maps D E) : Maps (R D) (R E) := by
  let w : C(D.total ⊕ (PUnit : Type u),E.reduced) :=
    ⟨Sum.elim (E.collapse.comp f.map) (fun _ => E.reduced.point),
      continuous_sumElim.mpr ⟨(E.collapse.comp f.map).continuous,continuous_const⟩⟩
  refine ptMap ⟨⟨Quot.lift w ?_,continuous_quot_lift _ w.continuous⟩,rfl⟩
  intro _ _ h
  cases h with
  | sectionPt x =>
    change E.collapse (f.map (D.sec x)) = _
    rw [f.based]
    exact Quot.sound (.sectionPt x)

abbrev Eval (D E : Sectioned X) := ab O D E →+ ab O (R D) (R E)

def Formula (ev : Eval O D E) : Prop :=
  ∃ (r : Reduction D) (s : Reduction E),
    ∀ n (f : Maps (stage D n) (stage E n)),
      ∃ g : Maps (reducedStage D n) (reducedStage E n),
        ev (cls (D := D) (E := E) n f) =
          cls (D := R D) (E := R E) n g ∧
        ∀ z, g.map (r.e n ((stage D n).collapse z)) =
          s.e n ((stage E n).collapse (f.map z))

def Representatives : Prop :=
  ∀ {X : TopCat.{u}} (D E : Sectioned X), ∃ ev : Eval O D E, Formula O ev

structure Natural where
  ev : ∀ {X : TopCat.{u}} (D E : Sectioned X), Eval O D E
  formula : ∀ {X : TopCat.{u}} (D E : Sectioned X), Formula O (ev D E)
  degreeZero : ∀ {X : TopCat.{u}} {D E : Sectioned X} (f : Maps D E),
    ev D E (cls (D := D) (E := E) 0 f) = cls (D := R D) (E := R E) 0 (reduce f)
  pre : ∀ {X : TopCat.{u}} {D E F : Sectioned X} (v : Maps D E) (x : ab O E F),
    ev D F (P.pre F v x) = P.pre (R F) (reduce v) (ev E F x)
  post : ∀ {X : TopCat.{u}} {D E F : Sectioned X} (v : Maps E F) (x : ab O D E),
    ev D F (FibreStableCone.post O D v x) =
      FibreStableCone.post O (R D) (reduce v) (ev D E x)

def naturality : Prop := ∀ (O : Operations.{u}) (P : Precomposition O),
  Representatives O → Nonempty (Natural O P)

structure ConeIso (v : Maps D E) where
  out : Maps (R (cone v)) (cone (reduce v))
  back : Maps (cone (reduce v)) (R (cone v))
  left : ∀ z, back.map (out.map z) = z
  right : ∀ z, out.map (back.map z) = z
  base : ∀ z, out.map ((cone v).collapse ((incl v).map z)) =
    (incl (reduce v)).map (E.collapse z)
  strip : ∀ t z, out.map ((cone v).collapse (cyl v (t,z))) =
    cyl (reduce v) (t,D.collapse z)
  delta : ∀ (r : Reduction D) z,
    (boundary (reduce v)).map (out.map z) = r.e 1 ((reduce (boundary v)).map z)

def cones : Prop := ∀ {X : TopCat.{u}} {D E : Sectioned X} (v : Maps D E),
  Nonempty (ConeIso v)


/-- Product convention for a possibly infinite parameter. Test in the
parameter variable before taking quotients. -/
def Tested (B : BasedSpace.{u}) {Z Y : Type u} [TopologicalSpace Z] [TopologicalSpace Y]
    (f : B → Z → Y) : Prop :=
  ∀ (K : TopCat.{u}) [LocallyCompactSpace K] (a : C(K,B)),
    Continuous (fun z : K × Z => f (a z.1) z.2)

structure Smash (B : Spectrum.{u}) (U : BasedSpace.{u}) where
  S : Spectrum.{u}
  gen : ∀ n, B.stage n → U → S.stage n
  axis : ∀ n b z, b = (B.stage n).point ∨ z = U.point → gen n b z = (S.stage n).point
  universal : ∀ n (Y : BasedSpace.{u}) (f : B.stage n → U → Y),
    Tested (B.stage n) f → (∀ b z, b = (B.stage n).point ∨ z = U.point → f b z = Y.point) →
    ∃! g : BasedMap (S.stage n) Y, ∀ b z, g (gen n b z) = f b z
  continuous : ∀ n, Tested (B.stage n) (gen n)
  step : ∀ n t b z, S.structureMap n (suspMk _ t (gen n b z)) =
    gen (n+1) (B.structureMap n (suspMk _ t b)) z
  ordinary : ∀ n, LocallyCompactSpace (B.stage n) →
    ∃ e : S.stage n ≃ₜ parameterSmash (B.stage n) U,
      ∀ b z, e (gen n b z) = smashPair _ U b z

/-- A strict parametrized map to a sequential family. The structure
maps on the target are given on the suspension generators. -/
structure Family where
  obj : ℕ → Sectioned X
  step : ∀ n, Maps (obj n).suspend (obj (n+1))

structure WithParameter (B : Spectrum.{u}) (D : Sectioned X) (Q : Family (X := X)) where
  val : ∀ n, B.stage n → D.total → (Q.obj n).total
  continuous : ∀ n, Tested (B.stage n) (val n)
  over : ∀ n b z, (Q.obj n).proj (val n b z) = D.proj z
  base : ∀ n z, val n (B.stage n).point z = (Q.obj n).sec (D.proj z)
  axis : ∀ n b x, val n b (D.sec x) = (Q.obj n).sec x
  step : ∀ n t b z, val (n+1) (B.structureMap n (suspMk _ t b)) z =
    (Q.step n).map ((Q.obj n).latitude (t,val n b z))

def spectrum : Prop :=
  ∀ {X : TopCat.{u}} (D : Sectioned X) (B : Spectrum.{u}) (Q : Family (X := X)),
    ∃ (M : Smash B D.reduced) (T : Spectrum.{u})
      (e : ∀ n, T.stage n ≃ₜ (Q.obj n).reduced),
      (∀ n, e n (T.stage n).point = (Q.obj n).reduced.point) ∧
      (∀ n t z, e (n+1) (T.structureMap n (suspMk _ t ((e n).symm ((Q.obj n).collapse z)))) =
        (Q.obj (n+1)).collapse ((Q.step n).map ((Q.obj n).latitude (t,z)))) ∧
      ∀ f : WithParameter B D Q, ∃! g : SpectrumMap M.S T,
        ∀ n b z, e n (g.level n (M.gen n b (D.collapse z))) =
          (Q.obj n).collapse (f.val n b z)


open Relative in
def signedLayers : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    (N : Natural O P) {X : TopCat.{u}} (D E : Sectioned X)
    {A B : Set X} (h : A ⊆ B) (n : ℤ),
    ∃ C : Comparison O P L D E h n,
    let m := (-(n+1)).toNat
    let T := stage E (n+1).toNat
    let W := stage (localObj D h) m
    let V := stage (obj D B) m
    (∀ x, N.ev V T (connecting O P E (change D h) n (C.iso x)) =
      P.pre (R T) (reduce C.delta)
        (N.ev W.suspend T (align O L (localObj D h) E _ _ _ _ (indices n) x))) ∧
    (∀ w z, (reduce C.delta).map (V.collapse
      (atWord (obj D B) m w ((includeBase D B).map z))) = W.suspend.reduced.point) ∧
    (∀ w t z, (reduce C.delta).map (V.collapse
      (atWord (obj D B) m w (cylinder D B (t,z)))) =
      W.suspend.collapse (W.latitude (unitInterval.symm t,
        atWord (localObj D h) m w (piece D h z)))) ∧
    ∀ x, N.ev (stage (localObj D h) (-n).toNat) (stage E n.toNat)
      (C.iso.symm (toLayer O P L E (change D h) n x)) =
      P.pre (R (stage E n.toNat)) (reduce (O.liftMap C.res (-n).toNat))
        (N.ev (stage (obj D A) (-n).toNat) (stage E n.toNat) x)

namespace Thom
open FibreThomTower FibreStableCone
variable {U V W Z : Sectioned pt.{u}}
structure Action (L : Cancellation O) (v : Maps U V) (w : Maps W Z)
    (f : Maps U W) (g : Maps V Z) (a b c d : ℕ) (h : Step a b c d) where
  map : Maps (cone (O.liftMap v b)) (cone (O.liftMap w b))
  base : ∀ z, map.map ((incl (O.liftMap v b)).map z) =
    (incl (O.liftMap w b)).map ((O.liftMap g b).map z)
  side : ∀ t z, map.map (cyl (O.liftMap v b) (t,z)) =
    cyl (O.liftMap w b) (t,(O.liftMap f b).map z)
  i : ∀ x, induced O g a b (induced O v a b x) = induced O w a b (induced O f a b x)
  j : ∀ x, post O (src a) map (quotient O v a b x) =
    quotient O w a b (induced O g a b x)
  k : ∀ x, FibreThomTower.connecting O L w a b c d h (post O (src a) map x) =
    induced O f c d (FibreThomTower.connecting O L v a b c d h x)

def compatibility : Prop :=
  ∀ (O : Operations.{u}) (L : Cancellation O), StableConeLaws O L →
    ∀ {U V W Z : Sectioned pt.{u}} (v : Maps U V) (w : Maps W Z)
      (f : Maps U W) (g : Maps V Z), (∀ z, g.map (v.map z) = w.map (f.map z)) →
      ∀ a b c d (h : Step a b c d), Nonempty (Action O L v w f g a b c d h)
end Thom

/-- Finite parameter stages agree with the parent tensor model, including
the specified homotopy on the old skeleton. -/
def finite : Prop :=
  parameterLaw.{u} → relativeEvaluation.{u} →
  ∀ {X : TopCat.{u}} (D E : Sectioned X) (B : BasedSpace.{u}), LocallyCompactSpace B →
    ∀ (A : Set X) (f : Maps (tensor D B) E) (H : Trivialization f A),
    ∃ (j : BasedMap (restrict (tensor D B) A).reduced (tensor D B).reduced)
      (e : (tensor D B).reduced ≃ₜ parameterSmash B D.reduced)
      (g : BasedMap (mappingCone j) E.reduced),
      (∀ z, j ((restrict (tensor D B) A).collapse z) = (tensor D B).collapse z.val) ∧
      (∀ b z, e ((tensor D B).collapse (pair D B (b,z))) = smashPair B D.reduced b (D.collapse z)) ∧
      (∀ b z, g (coneInclusion j (e.symm (smashPair B D.reduced b (D.collapse z)))) =
        E.collapse (f.map (pair D B (b,z)))) ∧
      (∀ t z, g (coneCylinder j (t,(restrict (tensor D B) A).collapse z)) =
        E.collapse (H.H (t,z))) ∧
      ∀ z, g (coneInclusion j z) = (reduce f).map z


def free (E : Sectioned X) : Family (X := X) :=
  ⟨stage E,fun n => ident (stage E n).suspend⟩

def prolong : Prop :=
  ∀ {X : TopCat.{u}} (D E : Sectioned X) (B : BasedSpace.{u}),
    CompactSpace B → T1Space B → LocallyCompactSpace B →
    ∃ e : Maps (tensor D B) E ≃ WithParameter (suspensionSpectrum B) D (free E),
      ∀ f b z, (e f).val 0 b z = f.map (pair D B (b,z))


open Relative in
def onPair : Prop :=
  ∀ {X : TopCat.{u}} (D E : Sectioned X) {A B : Set X} (h : A ⊆ B)
    (f : Maps (localObj D h) E),
    ∃ (u : Maps (restrict D B) (restrict E B)) (g : Maps (R (localObj D h)) (R (restrict E B)))
      (H : Trivialization u {x | x.val ∈ A}),
      (∀ z, (u.map z).val = f.map (piece D h z)) ∧
      (∀ t z, (H.H (t,z)).val = f.map (edge D h (t,⟨z.val.val,z.property⟩))) ∧
      (∀ z, g.map ((localObj D h).collapse (piece D h z)) =
        (restrict E B).collapse (u.map z)) ∧
      ∀ t z, g.map ((localObj D h).collapse (edge D h (t,z))) =
        (restrict E B).collapse (H.H (t,⟨⟨z.val,h z.property⟩,z.property⟩))

def pathReduction : Prop :=
  ∀ {X : TopCat.{u}} (E : Sectioned X),
    ∃ (j : Maps (R (paths E)) (R E)),
      (∀ z, j.map ((paths E).collapse z) = E.collapse z.val.1) ∧
      (∀ z, j.map ((reduce (unitMap E)).map z) = z) ∧
      Track (FibreStableCone.comp (reduce (unitMap E)) j) (ident (R (paths E)))

open P202.Cellular in
def ranks : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O) (N : Natural O P)
    {X U V : TopCat.{u}} [CWStructure X] (p : C(U,X)) (q : C(V,X))
    (k l : ℕ) (B : BasedSpace.{u}) (S : SectionTower O P L p q k l B)
    (a b : ℤ) (x : (sectionDiagram O P L (source p l B) (target q k)).total (a-b)),
    let D := stage (tensor (fibreCone p) B) (l+(b-a).toNat)
    let E := stage (paths (fibreCone q)) (k+(-(b-a)).toNat)
    ∀ m : ℕ, ∃ (n : ℕ) (_ : m ≤ n) (f : Maps (stage D n) (stage E n))
      (r : Reduction D) (s : Reduction E)
      (g : Maps (reducedStage D n) (reducedStage E n)),
      S.shift a b x = cls (D := D) (E := E) n f ∧
      N.ev D E (S.shift a b x) = cls (D := R D) (E := R E) n g ∧
      ∀ z, g.map (r.e n ((stage D n).collapse z)) =
        s.e n ((stage E n).collapse (f.map z))


/-- An inverse over the endpoint base, so both homotopies restrict to
every subcomplex, in contrast to forgetting the path. -/
def pathInverse : Prop :=
  ∀ {X V : TopCat.{u}} (q : C(V,X)), Fibration q →
    ∃ j : Maps (paths (fibreCone q)) (fibreCone q),
      Track (ident (fibreCone q)) (FibreStableCone.comp j (unitMap (fibreCone q))) ∧
      Track (ident (paths (fibreCone q))) (FibreStableCone.comp (unitMap (fibreCone q)) j)

variable {V : TopCat.{u}}
abbrev partProjection (q : C(V,X)) (A : Set X) :=
  pull q (show C(TopCat.of A,X) from ⟨Subtype.val,continuous_subtype_val⟩)

structure Output (D : Sectioned X) (Y : Set X → Sectioned pt.{u})
    (j : ∀ {A B : Set X}, A ⊆ B → Maps (Y A) (Y B)) where
  val : ∀ A, D.total → (Y A).total
  cont : ∀ A, IsClosed A → ContinuousOn (val A) (D.proj ⁻¹' A)
  axis : ∀ A x, val A (D.sec x) = (Y A).sec .unit
  natural : ∀ {A B : Set X} (h : A ⊆ B) (z), D.proj z ∈ A →
    (j h).map (val A z) = val B z

abbrev outputStage (q : C(V,X)) (n : ℕ) (A : Set X) := stage (atPt (thomOn q A)) n
abbrev outputMap (O : Operations.{u}) (q : C(V,X)) (n : ℕ) {A B : Set X} (h : A ⊆ B) :=
  O.liftMap (FibreThomTower.sub q h) n

structure Outputs (O : Operations.{u}) (q : C(V,X)) where
  out : ∀ n, Output (stage (fibreCone q) n) (outputStage q n) (outputMap O q n)
  centre_eq : ∀ (A : Set X) (x : A), (out 0).val A (centre q x.val) =
    coneInclusion (plusMap (partProjection q A)) (.inl x)
  radius_eq : ∀ A t v (h : q v ∈ A), (out 0).val A (radius q (t,v)) =
    coneCylinder (plusMap (partProjection q A)) (t,.inl ⟨(⟨q v,h⟩,v),rfl⟩)
  lat : ∀ n A t z, (out (n+1)).val A ((stage (fibreCone q) n).latitude (t,z)) =
    (outputStage q n A).latitude (t,(out n).val A z)

def outputs : Prop := ∀ (O : Operations.{u}) {X V : TopCat.{u}} (q : C(V,X)),
  Nonempty (Outputs O q)


def subspace (D : Sectioned X) {A B : Set X} (h : A ⊆ B) :
    Maps (R (restrict D A)) (R (restrict D B)) := by
  let j : C((restrict D A).total,(restrict D B).total) :=
    ⟨fun z => ⟨z.val,h z.property⟩,continuous_subtype_val.subtype_mk _⟩
  let w : C((restrict D A).total ⊕ (PUnit : Type u),(restrict D B).reduced) :=
    ⟨Sum.elim ((restrict D B).collapse.comp j) (fun _ => (restrict D B).reduced.point),
      continuous_sumElim.mpr ⟨((restrict D B).collapse.comp j).continuous,continuous_const⟩⟩
  refine ptMap ⟨⟨Quot.lift w ?_,continuous_quot_lift _ w.continuous⟩,rfl⟩
  intro _ _ r
  cases r with
  | sectionPt x => exact Quot.sound (.sectionPt (D := restrict D B) ⟨x.val,h x.property⟩)

structure Filtered (O : Operations.{u}) (L : Cancellation O) (q : C(V,X))
    (j : Maps (paths (fibreCone q)) (fibreCone q)) (Y : Outputs O q)
    (n : ℕ) (f : Maps D (stage (paths (fibreCone q)) n)) where
  atSet : ∀ (A : Set X), IsClosed A → Maps (R (restrict D A)) (outputStage q n A)
  formula : ∀ A h z, (atSet A h).map ((restrict D A).collapse z) =
    (Y.out n).val A ((O.liftMap j n).map (f.map z.val))
  square : ∀ {A B : Set X} (ha : IsClosed A) (hb : IsClosed B) (h : A ⊆ B) z,
    (atSet B hb).map ((subspace D h).map z) = (outputMap O q n h).map ((atSet A ha).map z)
  action : ∀ {A B : Set X} (ha : IsClosed A) (hb : IsClosed B) (h : A ⊆ B)
    a b c d (i : Step a b c d),
    Nonempty (Thom.Action O L (subspace D h) (outputMap O q n h)
      (atSet A ha) (atSet B hb) a b c d i)

def filteredEvaluation : Prop :=
  ∀ (O : Operations.{u}) (L : Cancellation O), FibreStableCone.StableConeLaws O L →
  ∀ {X V : TopCat.{u}} (q : C(V,X)), Fibration q →
  ∃ (j : Maps (paths (fibreCone q)) (fibreCone q)) (Y : Outputs O q),
    Track (ident (fibreCone q)) (FibreStableCone.comp j (unitMap (fibreCone q))) ∧
    Track (ident (paths (fibreCone q))) (FibreStableCone.comp (unitMap (fibreCone q)) j) ∧
    ∀ (D : Sectioned X) (n : ℕ) (f : Maps D (stage (paths (fibreCone q)) n)),
      Nonempty (Filtered O L q j Y n f)


open Relative in
def input (D : Sectioned X) (A : Set X) (z : part D A) :=
  (restrict D A).collapse z

abbrev subAb (O : Operations.{u}) (D : Sectioned X) (q : C(V,X)) (k : ℕ) (A : Set X) :=
  ab O (R (restrict D A)) (outputStage q k A)

structure Coordinates (D : Sectioned X) (U : Sectioned pt.{u}) where
  val : D.total → U.total
  axis : ∀ x, val (D.sec x) = U.sec .unit

structure StableEvaluation (O : Operations.{u}) (P : Precomposition O) (q : C(V,X))
    (Y : Outputs O q) (k : ℕ) where
  levels : ∀ A n, Coordinates (stage (stage (fibreCone q) k) n) (stage (outputStage q k A) n)
  start : ∀ A z, (levels A 0).val z = (Y.out k).val A z
  step : ∀ A n t z, (levels A (n+1)).val ((stage (stage (fibreCone q) k) n).latitude (t,z)) =
    (stage (outputStage q k A) n).latitude (t,(levels A n).val z)
  eval : ∀ (D : Sectioned X) (A : Set X), IsClosed A →
    ab O D (stage (fibreCone q) k) →+ subAb O D q k A
  formula : ∀ (D : Sectioned X) (A : Set X) (h : IsClosed A) n
    (f : Maps (stage D n) (stage (stage (fibreCone q) k) n)),
    ∃ g : Maps (stage (R (restrict D A)) n) (stage (outputStage q k A) n),
      eval D A h (cls (D := D) (E := stage (fibreCone q) k) n f) =
        cls (D := R (restrict D A)) (E := outputStage q k A) n g ∧
      ∀ w z, g.map (atWord (R (restrict D A)) n w (input D A z)) =
        (levels A n).val (f.map (atWord D n w z.val))
  square : ∀ D {A B : Set X} (ha : IsClosed A) (hb : IsClosed B) (h : A ⊆ B)
    (x : ab O D (stage (fibreCone q) k)),
    P.pre (outputStage q k B) (subspace D h) (eval D B hb x) =
      FibreStableCone.post O (R (restrict D A)) (outputMap O q k h) (eval D A ha x)

def stable : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O)
    {X V : TopCat.{u}} (q : C(V,X)) (Y : Outputs O q) (k : ℕ),
    Nonempty (StableEvaluation O P q Y k)

open P202.Cellular in
def closedSkeleton : Prop :=
  ∀ (X : TopCat.{u}) [CWStructure X] [Finite (Σ n, Cell X n)] (j : ℤ), IsClosed (skeleton X j)


def restrictMap (v : Maps D E) (A : Set X) : Maps (restrict D A) (restrict E A) where
  map := ⟨fun z => ⟨v.map z.val,(v.over z.val).symm ▸ z.property⟩,
    (v.map.continuous.comp continuous_subtype_val).subtype_mk _⟩
  «over» z := Subtype.ext (v.over z.val)
  based x := Subtype.ext (v.based x.val)
  vanishes _ h := h.elim

def pairing {O : Operations.{u}} {P : Precomposition O}
    {q : C(V,X)} {Y : Outputs O q} {k : ℕ}
    (e : StableEvaluation O P q Y k) (j : Maps (paths (fibreCone q)) (fibreCone q))
    (D : Sectioned X) (A : Set X) (h : IsClosed A) :
    ab O D (target q k) →+ subAb O D q k A :=
  (e.eval D A h).comp (FibreStableCone.post O D (O.liftMap j k))

def compatibility : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O) {X V : TopCat.{u}} (q : C(V,X))
    (Y : Outputs O q) (k : ℕ) (e : StableEvaluation O P q Y k)
    (j : Maps (paths (fibreCone q)) (fibreCone q)),
    (∀ {D E : Sectioned X} (v : Maps D E) (A : Set X) (h : IsClosed A)
      (x : ab O E (target q k)),
      pairing e j D A h (P.pre (target q k) v x) =
        P.pre (outputStage q k A) (reduce (restrictMap v A)) (pairing e j E A h x)) ∧
    ∀ (D : Sectioned X) {A B : Set X} (ha : IsClosed A) (hb : IsClosed B) (h : A ⊆ B)
      (x : ab O D (target q k)),
      P.pre (outputStage q k B) (subspace D h) (pairing e j D B hb x) =
        FibreStableCone.post O (R (restrict D A)) (outputMap O q k h) (pairing e j D A ha x)


open Relative in
def restrictedCone : Prop :=
  ∀ {X V : TopCat.{u}} (q : C(V,X)) (A : Set X), IsClosed A →
    ∃ e : (restrict (fibreCone q) A).reduced ≃ₜ thomOn q A,
      e (restrict (fibreCone q) A).reduced.point = (thomOn q A).point ∧
      (∀ x : A, e (input (fibreCone q) A ⟨centre q x.val,x.property⟩) =
        coneInclusion (plusMap (partProjection q A)) (.inl x)) ∧
      ∀ t v (h : q v ∈ A), e (input (fibreCone q) A ⟨radius q (t,v),h⟩) =
        coneCylinder (plusMap (partProjection q A)) (t,.inl ⟨(⟨q v,h⟩,v),rfl⟩)

def restrictedTensor : Prop :=
  parameterLaw.{u} →
  ∀ {X : TopCat.{u}} (D : Sectioned X) (A : Set X), IsClosed A →
    ∀ (B : BasedSpace.{u}), LocallyCompactSpace B →
    ∃ e : (restrict (tensor D B) A).reduced ≃ₜ parameterSmash B (restrict D A).reduced,
      e (restrict (tensor D B) A).reduced.point = (parameterSmash B (restrict D A).reduced).point ∧
      ∀ b (z : Relative.part D A),
        e (input (tensor D B) A ⟨pair D B (b,z.val),z.property⟩) =
          smashPair B (restrict D A).reduced b (input D A z)

def restrictedSuspension : Prop :=
  ∀ {X : TopCat.{u}} (D : Sectioned X) (A : Set X), IsClosed A →
    ∃ e : (restrict D.suspend A).reduced ≃ₜ (R (restrict D A)).suspend.total,
      e (restrict D.suspend A).reduced.point = (R (restrict D A)).suspend.sec .unit ∧
      ∀ t (z : Relative.part D A),
        e (input D.suspend A ⟨D.latitude (t,z.val),z.property⟩) =
          (R (restrict D A)).latitude (t,input D A z)


namespace Transport
open FibreThomTower FibreStableCone Relative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
structure Arrow where
  U : Sectioned pt.{u}
  V : Sectioned pt.{u}
  v : Maps U V

variable (L : Cancellation O)
abbrev lo (v : Arrow.{u}) (a b : ℕ) := grp O a b v.U
abbrev hi (v : Arrow.{u}) (a b : ℕ) := grp O a b v.V
abbrev rel (v : Arrow.{u}) (a b : ℕ) := layer O v.v a b
abbrev bd (v : Arrow.{u}) (a b : ℕ) := grp O a (b+1) v.U
abbrev delta (v : Arrow.{u}) (a b : ℕ) :=
  post O (src a) (boundary (O.liftMap v.v b))

structure Morph (v w : Arrow.{u}) (a b c d : ℕ) where
  left : lo O v a b →+ lo O w c d
  right : hi O v a b →+ hi O w c d
  middle : rel O v a b →+ rel O w c d
  last : bd O v a b →+ bd O w c d
  i : ∀ x, right (induced O v.v a b x) = induced O w.v c d (left x)
  j : ∀ x, middle (quotient O v.v a b x) = quotient O w.v c d (right x)
  k : ∀ x, last (delta O v a b x) = delta O w c d (middle x)

structure Change (v : Arrow.{u}) (a b c d : ℕ) where
  left : lo O v a b ≃+ lo O v c d
  right : hi O v a b ≃+ hi O v c d
  middle : rel O v a b ≃+ rel O v c d
  last : bd O v a b ≃+ bd O v c d
  i : ∀ x, right (induced O v.v a b x) = induced O v.v c d (left x)
  j : ∀ x, middle (quotient O v.v a b x) = quotient O v.v c d (right x)
  k : ∀ x, last (delta O v a b x) = delta O v c d (middle x)

variable {O} {v w : Arrow.{u}} {a b c d e f : ℕ}
def Change.trans (p : Change O v a b c d) (q : Change O v c d e f) :
    Change O v a b e f where
  left := p.left.trans q.left
  right := p.right.trans q.right
  middle := p.middle.trans q.middle
  last := p.last.trans q.last
  i x := (congrArg q.right (p.i x)).trans (q.i _)
  j x := (congrArg q.middle (p.j x)).trans (q.j _)
  k x := (congrArg q.last (p.k x)).trans (q.k _)

def refl (O : Operations.{u}) (v : Arrow.{u}) (a b : ℕ) : Change O v a b a b :=
  ⟨.refl _,.refl _,.refl _,.refl _,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- The last vertex uses the transposition of cone and suspension coordinates.
This keeps the quotient unsigned and records the boundary sign geometrically. -/
def suspendClass (O : Operations.{u}) (L : Cancellation O) (U V : Sectioned pt.{u}) :
    ab O U V ≃+ ab O U.suspend V.suspend :=
  letI := O.group U V ∅
  letI := O.group U.suspend V.suspend ∅
  (L.drop U V ∅).symm

structure One (O : Operations.{u}) (L : Cancellation O) (v : Arrow.{u}) (a b : ℕ) where
  change : Change O v a b (a+1) (b+1)
  coneMap : Maps (cone (O.liftMap v.v b)).suspend (cone (O.liftMap v.v (b+1)))
  twist : Maps (stage v.U b).suspend.suspend (stage v.U b).suspend.suspend
  base : ∀ t z, coneMap.map ((cone (O.liftMap v.v b)).latitude
    (t,(incl (O.liftMap v.v b)).map z)) =
    (incl (O.liftMap v.v (b+1))).map ((stage v.V b).latitude (t,z))
  side : ∀ t s z, coneMap.map ((cone (O.liftMap v.v b)).latitude
    (t,cyl (O.liftMap v.v b) (s,z))) =
    cyl (O.liftMap v.v (b+1)) (s,(stage v.U b).latitude (t,z))
  swap : ∀ t s z, twist.map ((stage v.U b).suspend.latitude (t,(stage v.U b).latitude (s,z))) =
    (stage v.U b).suspend.latitude (s,(stage v.U b).latitude (t,z))
  left : ∀ x, change.left x = suspendClass O L (src a) (stage v.U b) x
  right : ∀ x, change.right x = suspendClass O L (src a) (stage v.V b) x
  middle : ∀ x, change.middle x = post O (src (a+1)) coneMap
    (suspendClass O L (src a) (cone (O.liftMap v.v b)) x)
  last : ∀ x, change.last x = post O (src (a+1)) twist
    (suspendClass O L (src a) (stage v.U b).suspend x)

inductive Route (O : Operations.{u}) (L : Cancellation O) (v : Arrow.{u}) (a b : ℕ) :
    ∀ {c d}, Change O v a b c d → Prop
| start : Route O L v a b (refl O v a b)
| next {c d : ℕ} {p : Change O v a b c d} : Route O L v a b p →
    (s : One O L v c d) → Route O L v a b (p.trans s.change)

def origin (D : Sectioned X) {A B : Set X} (h : A ⊆ B) : Arrow.{u} :=
  ⟨_,_,subspace D h⟩
def dest (q : C(V,X)) {A B : Set X} (h : A ⊆ B) : Arrow.{u} :=
  ⟨_,_,sub q h⟩

lemma flatten (D : Sectioned X) (r n : ℕ) : stage (stage D r) n = stage D (r+n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Sectioned.suspend ih

structure Face (O : Operations.{u}) (v w : Arrow.{u}) (r s : ℕ) where
  l : Maps (stage v.U r) (stage w.U s)
  g : Maps (stage v.V r) (stage w.V s)
  m : Maps (cone (O.liftMap v.v r)) (cone (O.liftMap w.v s))
  comm : ∀ z, g.map ((O.liftMap v.v r).map z) = (O.liftMap w.v s).map (l.map z)
  base : ∀ z, m.map ((incl (O.liftMap v.v r)).map z) = (incl (O.liftMap w.v s)).map (g.map z)
  side : ∀ t z, m.map (cyl (O.liftMap v.v r) (t,z)) = cyl (O.liftMap w.v s) (t,l.map z)

def Realizes {r s z : ℕ} (p : Change O v a b z r) (t : Change O w c d z s)
    (u : Morph O v w a b c d) (i : Face O v w r s) : Prop :=
  (∀ x, t.left (u.left x) = post O (src z) i.l (p.left x)) ∧
  (∀ x, t.right (u.right x) = post O (src z) i.g (p.right x)) ∧
  (∀ x, t.middle (u.middle x) = post O (src z) i.m (p.middle x)) ∧
  ∀ x, t.last (u.last x) = post O (src z) (O.liftMap i.l 1) (p.last x)

def normalizedAction : Prop :=
  ∀ (O : Operations.{u}) (L : Cancellation O), StableConeLaws O L →
  ∀ {X V : TopCat.{u}} (D : Sectioned X) (q : C(V,X)) (Y : Outputs O q)
    {A B : Set X} (_ : IsClosed A) (_ : IsClosed B) (h : A ⊆ B)
    (r s a b c d : ℕ), a + r + d = c + s + b →
    ∀ N z : ℕ, b ≤ r+N → d ≤ s+N → a + (r+N) = z + b → c + (s+N) = z + d →
    ∃ act : Stable (stage D r) (stage (fibreCone q) s) ∅ →
      Morph O (origin D h) (dest q h) a b c d,
    ∀ n : ℕ, ∃ (p : Change O (origin D h) a b (z+n) (r+(N+n)))
      (t : Change O (dest q h) c d (z+n) (s+(N+n))),
      Route O L (origin D h) a b p ∧ Route O L (dest q h) c d t ∧
      ∀ f : Maps (stage (stage D r) (N+n)) (stage (stage (fibreCone q) s) (N+n)),
        let F := renameMap (flatten D r (N+n)) (flatten (fibreCone q) s (N+n)) f
        ∃ i : Face O (origin D h) (dest q h) (r+(N+n)) (s+(N+n)),
          (∀ w u, i.l.map (atWord (origin D h).U _ w (input D A u)) =
            (Y.out _).val A (F.map (atWord D _ w u.val))) ∧
          (∀ w u, i.g.map (atWord (origin D h).V _ w (input D B u)) =
            (Y.out _).val B (F.map (atWord D _ w u.val))) ∧
          Realizes p t (act (cls (D := stage D r) (E := stage (fibreCone q) s) (N+n) f)) i
def alignedBoundary : Prop :=
  ∀ (O : Operations.{u}) (L : Cancellation O) (v w : Arrow.{u}) (a b c d : ℕ)
    (u : Morph O v w a b c d) (a' b' c' d' : ℕ) (i : Step a b a' b') (j : Step c d c' d'),
    ∃ next : grp O a' b' v.U →+ grp O c' d' w.U,
      (∀ x, next (FibreThomTower.align O L v.U a b a' b' i x) =
        FibreThomTower.align O L w.U c d c' d' j (u.last x)) ∧
      ∀ x, next (FibreThomTower.connecting O L v.v a b a' b' i x) =
        FibreThomTower.connecting O L w.v c d c' d' j (u.middle x)

def heights : Prop :=
  ∀ (k l : ℕ) (i n : ℤ) (m : ℕ),
    let r := l + i.toNat
    let s := k + (-i).toNat
    let a := pos k n
    let b := neg k n
    let c := pos l (n-i)
    let d := neg l (n-i)
    a + r + d = c + s + b ∧
    ∃ N z : ℕ, m ≤ N ∧ b ≤ r+N ∧ d ≤ s+N ∧ a+(r+N) = z+b ∧ c+(s+N) = z+d
end Transport
end IndexGeometry.TOP08.FilteredPairing
