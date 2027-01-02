import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ExactCouple
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomFamilies

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP08.FibreEvaluationSpec
open ThomFamily
universe u
variable {X : TopCat.{u}} (D E : Sectioned X)

/-- Smash with a constant based parameter, retaining a section even over the empty set. -/
inductive Axis (B : BasedSpace.{u}) :
    X ⊕ (B × D.total) → X ⊕ (B × D.total) → Prop
| base (z : D.total) : Axis B (.inr (B.point,z)) (.inl (D.proj z))
| sec (b : B) (x : X) : Axis B (.inr (b,D.sec x)) (.inl x)

def tensor (B : BasedSpace.{u}) : Sectioned X where
  total := TopCat.of (Quot (Axis D B))
  proj := ⟨Quot.lift (Sum.elim id (fun z => D.proj z.2)) (by
    intro _ _ h
    cases h with
    | base => rfl
    | sec b x => exact D.law x), continuous_quot_lift _
      (continuous_sumElim.mpr ⟨continuous_id,D.proj.continuous.comp continuous_snd⟩)⟩
  sec := ⟨fun x => Quot.mk (Axis D B) (.inl x),continuous_quot_mk.comp continuous_inl⟩
  law _ := rfl

def pair (B : BasedSpace.{u}) : C(B × D.total,(tensor D B).total) :=
  ⟨fun z => Quot.mk _ (.inr z), continuous_quot_mk.comp continuous_inr⟩

/-- Ordinary quotient topology for locally compact parameter spaces. -/
def parameterSmash (B U : BasedSpace.{u}) : BasedSpace.{u} :=
  based (Quot (collapseRel fun z : B × U => z.1 = B.point ∨ z.2 = U.point))
    (Quot.mk _ (B.point,U.point))

def smashPair (B U : BasedSpace.{u}) (b : B) (z : U) : parameterSmash B U :=
  Quot.mk _ (b,z)

def parameterLaw : Prop :=
  ∀ {X : TopCat.{u}} (D : Sectioned X) (B : BasedSpace.{u}), LocallyCompactSpace B →
    ∃ e : (tensor D B).reduced ≃ₜ parameterSmash B D.reduced,
      e (tensor D B).reduced.point = (parameterSmash B D.reduced).point ∧
      ∀ b z, e ((tensor D B).collapse (pair D B (b,z))) = smashPair B D.reduced b (D.collapse z)

structure MapRel (A : Set X) where
  map : C(D.total,E.total)
  over : ∀ z, E.proj (map z) = D.proj z
  based : ∀ x, map (D.sec x) = E.sec x
  vanishes : ∀ z, D.proj z ∈ A → map z = E.sec (D.proj z)

variable {D E} {A : Set X}

def Track (f g : MapRel D E A) : Prop :=
  ∃ H : C(I × D.total,E.total),
    (∀ z, H (0,z) = f.map z) ∧ (∀ z, H (1,z) = g.map z) ∧
    (∀ t z, E.proj (H (t,z)) = D.proj z) ∧
    (∀ t x, H (t,D.sec x) = E.sec x) ∧
    ∀ t z, D.proj z ∈ A → H (t,z) = E.sec (D.proj z)

def Raises (f : MapRel D E A) (g : MapRel D.suspend E.suspend A) : Prop :=
  ∀ t z, g.map (D.latitude (t,z)) = E.latitude (t,f.map z)

def stage (D : Sectioned X) : ℕ → Sectioned X
  | 0 => D
  | n+1 => (stage D n).suspend

variable (D E A)
abbrev Rep := Σ n : ℕ, MapRel (stage D n) (stage E n) A
inductive Move : Rep D E A → Rep D E A → Prop
| track {n f g} : Track f g → Move ⟨n,f⟩ ⟨n,g⟩
| raise {n f g} : Raises f g → Move ⟨n,f⟩ ⟨n+1,g⟩

def Stable := Quot (Move D E A)

/-- Normalization by the ranks k and l. In degree i one maps
Σ^(l+i⁺)P to Σ^(k+i⁻)Q before common suspension. -/
def Sections {U V : TopCat.{u}} (p : C(U,X)) (q : C(V,X))
    (k l : ℕ) (i : ℤ) (B : BasedSpace.{u}) (A : Set X) :=
  Stable (stage (tensor (fibreCone p) B) (l+i.toNat))
    (stage (fibreCone q) (k+(-i).toNat)) A

abbrev ThomRep := Σ n : ℕ, BasedMap (stage D n).reduced (stage E n).reduced

def Suspends {D E : Sectioned X} (f : BasedMap D.reduced E.reduced)
    (g : BasedMap D.suspend.reduced E.suspend.reduced) : Prop :=
  ∀ (e : D.suspend.reduced ≃ₜ suspension D.reduced)
    (e' : E.suspend.reduced ≃ₜ suspension E.reduced),
    e D.suspend.reduced.point = (suspension D.reduced).point →
    e' E.suspend.reduced.point = (suspension E.reduced).point →
    (∀ t z, e (D.suspend.collapse (D.latitude (t,z))) = suspMk _ t (D.collapse z)) →
    (∀ t z, e' (E.suspend.collapse (E.latitude (t,z))) = suspMk _ t (E.collapse z)) →
    ∀ z, e' (g z) = suspMap f (e z)

inductive ThomMove : ThomRep D E → ThomRep D E → Prop
| track {n} {f g : BasedMap (stage D n).reduced (stage E n).reduced} :
    f.hom.HomotopicRel g.hom {(stage D n).reduced.point} → ThomMove ⟨n,f⟩ ⟨n,g⟩
| raise {n} {f : BasedMap (stage D n).reduced (stage E n).reduced}
    {g : BasedMap (stage D (n+1)).reduced (stage E (n+1)).reduced} :
    Suspends (D := stage D n) (E := stage E n) f g → ThomMove ⟨n,f⟩ ⟨n+1,g⟩

def ThomClasses := Quot (ThomMove D E)

def evaluation : Prop :=
  ∀ {X : TopCat.{u}} (D E : Sectioned X) (A : Set X),
    (∀ f : MapRel D E A, ∃ g, Raises f g) ∧
    ∃ ev : Stable D E A → ThomClasses D E,
      ∀ n (f : MapRel (stage D n) (stage E n) A),
      ∃ g : BasedMap (stage D n).reduced (stage E n).reduced,
        ev (Quot.mk _ ⟨n,f⟩) = Quot.mk _ ⟨n,g⟩ ∧
        (∀ z, g ((stage D n).collapse z) = (stage E n).collapse (f.map z)) ∧
        ∀ z, (stage D n).proj z ∈ A → g ((stage D n).collapse z) = (stage E n).reduced.point


inductive SameStage : Rep D E A → Rep D E A → Prop
| related {n f g} : Track f g → SameStage ⟨n,f⟩ ⟨n,g⟩

def finiteWitness : Prop :=
  ∀ {X : TopCat.{u}} (D E : Sectioned X) (A : Set X),
    ∃ step : Rep D E A → Rep D E A,
      (∀ n (f : MapRel (stage D n) (stage E n) A),
        ∃ g, Raises f g ∧ step ⟨n,f⟩ = ⟨n+1,g⟩) ∧
      ∀ p q, Quot.mk (Move D E A) p = Quot.mk (Move D E A) q ↔
        ∃ i j : ℕ, SameStage D E A (step^[i] p) (step^[j] q)


/-- Restrict along the inclusion A → X, keeping the fibre point. -/
def restrict (D : Sectioned X) (A : Set X) : Sectioned (TopCat.of A) where
  total := TopCat.of {z : D.total // D.proj z ∈ A}
  proj := ⟨fun z => ⟨D.proj z.val,z.property⟩,
    (D.proj.continuous.comp continuous_subtype_val).subtype_mk _⟩
  sec := ⟨fun x => ⟨D.sec x.val,(D.law x.val).symm ▸ x.property⟩,
    (D.sec.continuous.comp continuous_subtype_val).subtype_mk _⟩
  law x := Subtype.ext (D.law x.val)

structure Trivialization {D E : Sectioned X} (f : MapRel D E ∅) (A : Set X) where
  H : C(I × (restrict D A).total,E.total)
  start : ∀ z, H (0,z) = f.map z.val
  finish : ∀ z, H (1,z) = E.sec (D.proj z.val)
  over : ∀ t z, E.proj (H (t,z)) = D.proj z.val
  axis : ∀ t (x : A), H (t,(restrict D A).sec x) = E.sec x.val

def relativeEvaluation : Prop :=
  ∀ {X : TopCat.{u}} (D : Sectioned X) (A : Set X),
    ∃ j : BasedMap (restrict D A).reduced D.reduced,
      (∀ z, j ((restrict D A).collapse z) = D.collapse z.val) ∧
      ∀ (E : Sectioned X) (f : MapRel D E ∅) (h : Trivialization f A),
        ∃ g : BasedMap (mappingCone j) E.reduced,
          (∀ z, g (coneInclusion j (D.collapse z)) = E.collapse (f.map z)) ∧
          ∀ t z, g (coneCylinder j (t,(restrict D A).collapse z)) = E.collapse (h.H (t,z))


def cls {D E : Sectioned X} {A : Set X} (n : ℕ)
    (f : MapRel (stage D n) (stage E n) A) : Stable D E A :=
  Quot.mk (Move D E A) ⟨n,f⟩

def GroupLaw (D E : Sectioned X) (A : Set X) (G : AddCommGroup (Stable D E A)) : Prop :=
      (∀ n (f : MapRel (stage D n) (stage E n) A),
        (∀ z, f.map z = (stage E n).sec ((stage D n).proj z)) →
          cls (D := D) (E := E) n f = G.zero) ∧
      ∀ n (f g : MapRel (stage D (n+2)) (stage E (n+2)) A),
        ∃ h : MapRel (stage D (n+2)) (stage E (n+2)) A,
          G.add (cls (D := D) (E := E) (n+2) f) (cls (D := D) (E := E) (n+2) g) =
            cls (D := D) (E := E) (n+2) h ∧
          ∀ (t : I) z, h.map ((stage D (n+1)).latitude (t,z)) =
            if (t : ℝ) ≤ 1 / 2 then
              f.map ((stage D (n+1)).latitude (Set.projIcc 0 1 zero_le_one (2*t),z))
            else g.map ((stage D (n+1)).latitude (Set.projIcc 0 1 zero_le_one (2*t-1),z))

def sectionGroups : Prop :=
  ∀ {X : TopCat.{u}} (D E : Sectioned X) (A : Set X),
    ∃ G : AddCommGroup (Stable D E A), GroupLaw D E A G

open P202.Cellular

def atPt (U : BasedSpace.{u}) : Sectioned pt.{u} :=
  ⟨U.space,.const _ .unit,.const _ U.point,fun _ => rfl⟩

def ptMap {U V : BasedSpace.{u}} (f : BasedMap U V) : MapRel (atPt U) (atPt V) ∅ :=
  ⟨f.hom,fun _ => rfl,fun _ => f.point_eq,fun _ h => h.elim⟩

def thomIn {Y : TopCat.{u}} (p : C(Y,X)) (S : Set X) :=
  (comparison p (show C(TopCat.of S,X) from ⟨Subtype.val,continuous_subtype_val⟩)).map

def thomOn {Y : TopCat.{u}} (p : C(Y,X)) (S : Set X) :=
  space (pull p (show C(TopCat.of S,X) from ⟨Subtype.val,continuous_subtype_val⟩))

/-- πᵢ of the rank-k desuspension, with the two zero-sphere points in universe u. -/
abbrev sphereSource (j : ℤ) :=
  stage (atPt (TOP05.Spaces.plus pt.{u})) j.toNat

abbrev thomPi {Y : TopCat.{u}} (p : C(Y,X)) (k : ℕ) (i : ℤ) :=
  Stable (sphereSource.{u} (i+k)) (stage (atPt (space p)) (-(i+k)).toNat) ∅

/-- Morphisms of section groups induced by postcomposition and relaxing a zero locus. -/
structure Operations where
  group : ∀ {X : TopCat.{u}} (D E : Sectioned X) (A : Set X), AddCommGroup (Stable D E A)
  law : ∀ {X : TopCat.{u}} (D E : Sectioned X) (A : Set X), GroupLaw D E A (group D E A)
  liftMap : ∀ {X : TopCat.{u}} {E F : Sectioned X}, MapRel E F ∅ →
    ∀ n, MapRel (stage E n) (stage F n) ∅
  start : ∀ {X : TopCat.{u}} {E F : Sectioned X} (v : MapRel E F ∅), liftMap v 0 = v
  step : ∀ {X : TopCat.{u}} {E F : Sectioned X} (v : MapRel E F ∅) n,
    Raises (liftMap v n) (liftMap v (n+1))
  push : ∀ {X : TopCat.{u}} (D : Sectioned X) {E F : Sectioned X} {A B : Set X},
    B ⊆ A → MapRel E F ∅ →
    letI := group D E A
    letI := group D F B
    Stable D E A →+ Stable D F B
  formula : ∀ {X : TopCat.{u}} (D : Sectioned X) {E F : Sectioned X} {A B : Set X}
    (h : B ⊆ A) (v : MapRel E F ∅) n (f : MapRel (stage D n) (stage E n) A),
    ∃ g : MapRel (stage D n) (stage F n) B,
      push D h v (cls (D := D) (E := E) n f) = cls (D := D) (E := F) n g ∧
      ∀ z, g.map z = (liftMap v n).map (f.map z)

def ident (D : Sectioned X) : MapRel D D ∅ :=
  ⟨.id _,fun _ => rfl,fun _ => rfl,fun _ h => h.elim⟩

def secFil (O : Operations.{u}) [CWStructure X] (D E : Sectioned X) (j : ℤ) :
    letI := O.group D E ∅
    AddSubgroup (Stable D E ∅) :=
  letI : ∀ {Z : TopCat.{u}} (U V : Sectioned Z) (S : Set Z), AddCommGroup (Stable U V S) := @O.group
  (O.push D (Set.empty_subset (skeleton X (j-1))) (ident E)).range

def thomFil (O : Operations.{u}) [CWStructure X] {Y : TopCat.{u}}
    (p : C(Y,X)) (k : ℕ) (i j : ℤ) :
    letI := O.group (sphereSource.{u} (i+k)) (stage (atPt (space p)) (-(i+k)).toNat) ∅
    AddSubgroup (thomPi p k i) :=
  letI : ∀ {Z : TopCat.{u}} (U V : Sectioned Z) (S : Set Z), AddCommGroup (Stable U V S) := @O.group
  (O.push (sphereSource.{u} (i+k)) (Set.Subset.refl ∅)
    (O.liftMap (ptMap (thomIn p (skeleton X j))) (-(i+k)).toNat)).range

def bounds (O : Operations.{u}) : Prop :=
  ∀ (X : TopCat.{u}) [CWStructure X] [Finite (Σ n, Cell X n)],
    ∃ d : ℤ, 0 ≤ d ∧
    (∀ D E : Sectioned X,
      letI := O.group D E ∅
      Antitone (secFil O D E) ∧ (∀ j ≤ 0, secFil O D E j = ⊤) ∧
      ∀ j > d, secFil O D E j = ⊥) ∧
    ∀ {Y : TopCat.{u}} (p : C(Y,X)) (k : ℕ) (i : ℤ),
      letI := O.group (sphereSource.{u} (i+k)) (stage (atPt (space p)) (-(i+k)).toNat) ∅
      Monotone (thomFil O p k i) ∧ (∀ j < 0, thomFil O p k i j = ⊥) ∧
      ∀ j ≥ d, thomFil O p k i j = ⊤

def filtrations : Prop := ∃ O : Operations.{u}, bounds O

abbrev reducedStage {X : TopCat.{u}} (D : Sectioned X) (n : ℕ) :=
  stage (atPt D.reduced) n

structure Reduction (D : Sectioned X) where
  e : ∀ n, (stage D n).reduced ≃ₜ (reducedStage D n).total
  zero : ∀ z, e 0 z = z
  based : ∀ n, e n (stage D n).reduced.point = (reducedStage D n).sec .unit
  lat : ∀ n t z, e (n+1) ((stage D (n+1)).collapse ((stage D n).latitude (t,z))) =
    (reducedStage D n).latitude (t,e n ((stage D n).collapse z))

def additiveEvaluation : Prop :=
  ∃ O : Operations.{u}, bounds O ∧
    ∀ {X : TopCat.{u}} (D E : Sectioned X) (A : Set X),
      letI := O.group D E A
      letI := O.group (atPt D.reduced) (atPt E.reduced) ∅
      ∃ (r : Reduction D) (s : Reduction E)
        (ev : Stable D E A →+ Stable (atPt D.reduced) (atPt E.reduced) ∅),
        ∀ n (f : MapRel (stage D n) (stage E n) A),
          ∃ g : MapRel (reducedStage D n) (reducedStage E n) ∅,
            ev (cls (D := D) (E := E) n f) =
              cls (D := atPt D.reduced) (E := atPt E.reduced) n g ∧
            ∀ z, g.map (r.e n ((stage D n).collapse z)) =
              s.e n ((stage E n).collapse (f.map z))


namespace FibreCone
variable {U D : Sectioned X} (v : MapRel U D ∅)

inductive Rel : D.total ⊕ (I × U.total) → D.total ⊕ (I × U.total) → Prop
| bottom (z : U.total) : Rel (.inr (0,z)) (.inl (v.map z))
| top (z : U.total) : Rel (.inr (1,z)) (.inl (D.sec (U.proj z)))
| axis (t : I) (x : X) : Rel (.inr (t,U.sec x)) (.inl (D.sec x))

def cone : Sectioned X where
  total := TopCat.of (Quot (Rel v))
  proj := ⟨Quot.lift (Sum.elim D.proj (fun z => U.proj z.2)) (by
    intro _ _ h
    cases h with
    | bottom z => exact (v.over z).symm
    | top z => exact (D.law _).symm
    | axis t x => exact (U.law x).trans (D.law x).symm),
      continuous_quot_lift _ (continuous_sumElim.mpr
        ⟨D.proj.continuous,U.proj.continuous.comp continuous_snd⟩)⟩
  sec := ⟨fun x => Quot.mk (Rel v) (.inl (D.sec x)),
    continuous_quot_mk.comp (continuous_inl.comp D.sec.continuous)⟩
  law := D.law

def incl : MapRel D (cone v) ∅ :=
  ⟨⟨fun z => Quot.mk _ (.inl z),continuous_quot_mk.comp continuous_inl⟩,
    fun _ => rfl,fun _ => rfl,fun _ h => h.elim⟩

def cyl : C(I × U.total,(cone v).total) :=
  ⟨fun z => Quot.mk _ (.inr z),continuous_quot_mk.comp continuous_inr⟩

def boundary : MapRel (cone v) U.suspend ∅ := by
  let f : C((cone v).total,U.suspend.total) :=
    ⟨Quot.lift (Sum.elim (U.suspend.sec.comp D.proj) U.latitude) (by
      intro _ _ h
      cases h with
      | bottom z => exact (show U.latitude (0,z) = U.suspend.sec (U.proj z)
          from Quot.sound (.left z)).trans (congrArg U.suspend.sec (v.over z).symm)
      | top z => exact (show U.latitude (1,z) = U.suspend.sec (U.proj z)
          from Quot.sound (.right z)).trans (congrArg U.suspend.sec (D.law _).symm)
      | axis t x => exact (show U.latitude (t,U.sec x) = U.suspend.sec x
          from Quot.sound (.axis t x)).trans (congrArg U.suspend.sec (D.law x).symm)),
      continuous_quot_lift _ (continuous_sumElim.mpr
        ⟨(U.suspend.sec.comp D.proj).continuous,U.latitude.continuous⟩)⟩
  refine ⟨f,?_,fun x => congrArg U.suspend.sec (D.law x),fun _ h => h.elim⟩
  intro z
  induction z using Quot.ind with
  | _ z => cases z <;> rfl

end FibreCone

structure Precomposition (O : Operations.{u}) where
  pre : ∀ {X : TopCat.{u}} {U D : Sectioned X} (E : Sectioned X),
    MapRel U D ∅ →
    letI := O.group D E ∅
    letI := O.group U E ∅
    Stable D E ∅ →+ Stable U E ∅
  formula : ∀ {X : TopCat.{u}} {U D : Sectioned X} (E : Sectioned X)
      (v : MapRel U D ∅) n (f : MapRel (stage D n) (stage E n) ∅),
    ∃ g : MapRel (stage U n) (stage E n) ∅,
      pre E v (cls (D := D) (E := E) n f) = cls (D := U) (E := E) n g ∧
      ∀ z, g.map z = f.map ((O.liftMap v n).map z)

open FibreCone in
def cofiberExact : Prop :=
  ∃ (O : Operations.{u}) (P : Precomposition O), bounds O ∧
    ∀ {X : TopCat.{u}} {U D : Sectioned X} (E : Sectioned X) (v : MapRel U D ∅),
    letI : ∀ (K : Sectioned X), AddCommGroup (Stable K E ∅) := fun K => O.group K E ∅
    (∀ x, P.pre E (boundary v) x = 0 ↔ ∃ y, P.pre E (O.liftMap v 1) y = x) ∧
    (∀ x, P.pre E (incl v) x = 0 ↔ ∃ y, P.pre E (boundary v) y = x) ∧
    ∀ x, P.pre E v x = 0 ↔ ∃ y, P.pre E (incl v) y = x

end IndexGeometry.TOP08.FibreEvaluationSpec

end

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP08.FibreEvaluationSpec
open ThomFamily P202.Cellular
universe u
variable {X : TopCat.{u}} {D E F G : Sectioned X} {A : Set X}

def renameMap (h : D = F) (k : E = G) (f : MapRel D E A) : MapRel F G A :=
  h ▸ k ▸ f

lemma tail_eq (D : Sectioned X) (n : ℕ) : stage D.suspend n = stage D (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Sectioned.suspend ih

structure Cancellation (O : Operations.{u}) where
  drop : ∀ {X : TopCat.{u}} (D E : Sectioned X) (A : Set X),
    letI := O.group D.suspend E.suspend A
    letI := O.group D E A
    Stable D.suspend E.suspend A ≃+ Stable D E A
  formula : ∀ {X : TopCat.{u}} (D E : Sectioned X) (A : Set X)
    (n : ℕ) (f : MapRel (stage D.suspend n) (stage E.suspend n) A),
    drop D E A (cls (D := D.suspend) (E := E.suspend) n f) =
      cls (D := D) (E := E) (n+1) (renameMap (tail_eq D n) (tail_eq E n) f)

def cancellation : Prop := ∃ O : Operations.{u}, bounds O ∧ Nonempty (Cancellation O)


namespace Relative
variable (D : Sectioned X) (A : Set X)

abbrev part := {z : D.total // D.proj z ∈ A}

def axisPoint (x : A) : part D A :=
  ⟨D.sec x.val,(D.law x.val).symm ▸ x.property⟩

/-- Attach the fibrewise cone over A, keeping all points of the section over X. -/
inductive Rel : D.total ⊕ (I × part D A) → D.total ⊕ (I × part D A) → Prop
| bottom (z : part D A) : Rel (.inr (0,z)) (.inl z.val)
| top (z : part D A) : Rel (.inr (1,z)) (.inl (D.sec (D.proj z.val)))
| axis (t : I) (x : A) : Rel (.inr (t,axisPoint D A x)) (.inl (D.sec x.val))

def obj : Sectioned X where
  total := TopCat.of (Quot (Rel D A))
  proj := ⟨Quot.lift (Sum.elim D.proj (fun z => D.proj z.2.val)) (by
    intro _ _ h
    cases h with
    | bottom => rfl
    | top => exact (D.law _).symm
    | axis => rfl),continuous_quot_lift _ (continuous_sumElim.mpr
      ⟨D.proj.continuous,D.proj.continuous.comp (continuous_subtype_val.comp continuous_snd)⟩)⟩
  sec := ⟨fun x => Quot.mk (Rel D A) (.inl (D.sec x)),
    continuous_quot_mk.comp (continuous_inl.comp D.sec.continuous)⟩
  law := D.law

def includeBase : MapRel D (obj D A) ∅ :=
  ⟨⟨fun z => Quot.mk _ (.inl z),continuous_quot_mk.comp continuous_inl⟩,
   fun _ => rfl,fun _ => rfl,fun _ h => h.elim⟩

def cylinder : C(I × part D A,(obj D A).total) :=
  ⟨fun z => Quot.mk _ (.inr z),continuous_quot_mk.comp continuous_inr⟩

variable {A} {B : Set X}

def change (h : A ⊆ B) : MapRel (obj D A) (obj D B) ∅ := by
  let j : C(part D A, part D B) :=
    ⟨fun z => ⟨z.val,h z.property⟩,continuous_subtype_val.subtype_mk _⟩
  let v : C(I × part D A,(obj D B).total) :=
    ⟨fun z => cylinder D B (z.1,j z.2),
      (cylinder D B).continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))⟩
  let f : C((obj D A).total,(obj D B).total) :=
    ⟨Quot.lift (Sum.elim (includeBase D B).map v) (by
      intro _ _ r
      cases r with
      | bottom z => exact Quot.sound (.bottom (j z))
      | top z => exact Quot.sound (.top (j z))
      | axis t x => exact Quot.sound (.axis t ⟨x.val,h x.property⟩)),
      continuous_quot_lift _ (continuous_sumElim.mpr
        ⟨(includeBase D B).map.continuous,v.continuous⟩)⟩
  refine ⟨f,?_,fun _ => rfl,fun _ h => h.elim⟩
  intro z
  induction z using Quot.ind with
  | _ a => cases a <;> rfl

variable [CWStructure X]
def column (p : ℤ) := obj D (skeleton X (p-1))
def advance (p : ℤ) : MapRel (column D p) (column D (p+1)) ∅ :=
  change D (A := skeleton X (p-1)) (B := skeleton X (p+1-1)) (by
    intro x hx
    obtain ⟨n,hn,hc⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨n,by omega,hc⟩)

end Relative


namespace SectionDegree
open CategoryTheory FibreCone
variable (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)

def ab (D E : Sectioned X) : Ab.{u} :=
  letI := O.group D E ∅
  AddCommGrpCat.of (Stable D E ∅)

def pull (E : Sectioned X) (v : MapRel D F ∅) : ab O F E →+ ab O D E :=
  P.pre E v

/-- n is cohomological, so the total section degree is −n. -/
def degree (D E : Sectioned X) (n : ℤ) :=
  ab O (stage D (-n).toNat) (stage E n.toNat)

def restriction (E : Sectioned X) (v : MapRel D F ∅) (n : ℤ) :
    degree O F E n →+ degree O D E n :=
  pull O P (stage E n.toNat) (O.liftMap v (-n).toNat)

def Step (a b c d : ℕ) := (a = c+1 ∧ b = d) ∨ (a = c ∧ d = b+1)

lemma indices (n : ℤ) : Step (-n).toNat n.toNat (-(n+1)).toNat (n+1).toNat := by
  unfold Step
  omega

def align (D E : Sectioned X) (a b c d : ℕ) (h : Step a b c d) :
    ab O (stage D a) (stage E b) ≃+ ab O (stage D c).suspend (stage E d) := by
  refine if e : a = c+1 then ?_ else ?_
  · have e' : b = d := by unfold Step at h; omega
    subst a b
    exact AddEquiv.refl _
  · have h₁ : a = c := by unfold Step at h; omega
    have h₂ : d = b+1 := by unfold Step at h; omega
    subst a d
    letI := O.group (stage D c) (stage E b) ∅
    letI := O.group (stage D c).suspend (stage E b).suspend ∅
    exact (L.drop (stage D c) (stage E b) ∅).symm

def layer (E : Sectioned X) (v : MapRel D F ∅) (n : ℤ) : Ab.{u} :=
  ab O (cone (O.liftMap v (-(n+1)).toNat)) (stage E (n+1).toNat)

def toLayer (E : Sectioned X) (v : MapRel D F ∅) (n : ℤ) :
    degree O D E n →+ layer O E v n :=
  (pull O P (stage E (n+1).toNat) (boundary (O.liftMap v (-(n+1)).toNat))).comp
    (align O L D E _ _ _ _ (indices n)).toAddMonoidHom

def connecting (E : Sectioned X) (v : MapRel D F ∅) (n : ℤ) :
    layer O E v n →+ degree O F E (n+1) :=
  pull O P (stage E (n+1).toNat) (incl (O.liftMap v (-(n+1)).toNat))

end SectionDegree


open CategoryTheory AdvancedHomologicalAlgebra TOP05.Couples

structure Diagram where
  D : ℤ → ℤ → Ab.{u}
  E : ℤ → ℤ → Ab.{u}
  i : ∀ p n, D (p+1) n →+ D p n
  j : ∀ p n, D p n →+ E p n
  k : ∀ p n, E p n →+ D (p+1) (n+1)
  total : ℤ → Ab.{u}
  forget : ∀ p n, D p n →+ total n

namespace Diagram
variable (T : Diagram.{u})
structure Laws : Prop where
  ij : ∀ p n, Function.Exact (T.i p n) (T.j p n)
  jk : ∀ p n, Function.Exact (T.j p n) (T.k p n)
  ki : ∀ p n, Function.Exact (T.k p n) (T.i p (n+1))
  compat : ∀ p n x, T.forget p n (T.i p n x) = T.forget (p+1) n x
  low : ∀ p ≤ 0, ∀ n, Function.Bijective (T.forget p n)
  high : ∃ d : ℤ, ∀ p > d, ∀ n, ∀ x : T.D p n, x = 0

def Presents (C : Couple.{u}) (B : Target C) : Prop :=
  ∃ (d : ∀ p n, C.D p n ≃+ T.D p n) (e : ∀ p n, C.E p n ≃+ T.E p n)
    (t : ∀ n, B.A n ≃+ T.total n),
    (∀ p n x, d p n (TOP05.Couples.i C p n x) = T.i p n (d (p+1) n x)) ∧
    (∀ p n x, e p n (TOP05.Couples.j C p n x) = T.j p n (d p n x)) ∧
    (∀ p n x, d (p+1) (n+1) (TOP05.Couples.k C p n x) = T.k p n (e p n x)) ∧
    ∀ p n x, t n (B.f p n x) = T.forget p n (d p n x)

def Converges : Prop :=
  ∃ (C : Couple.{u}) (B : Target C) (S : Sequence C), T.Presents C B ∧
    ∀ p n, (B.f (p+1) n).range ≤ (B.f p n).range ∧
    ∃ N : ℕ, ∀ t ≥ N,
      ∃ π : (B.f p n).range →+ (S.page t p n).G, Function.Surjective π ∧
        (∀ x, π x = 0 ↔ x.val ∈ (B.f (p+1) n).range) ∧
        ∀ y hy, π ⟨B.f p n y,y,rfl⟩ = (S.page t p n).cls (TOP05.Couples.j C p n y) hy

end Diagram

open SectionDegree Relative in
def sectionDiagram (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    [CWStructure X] (D E : Sectioned X) : Diagram.{u} where
  D p n := degree O (column D p) E n
  E p n := layer O E (advance D p) n
  i p n := restriction O P E (advance D p) n
  j p n := toLayer O P L E (advance D p) n
  k p n := connecting O P E (advance D p) n
  total n := degree O D E n
  forget p n := restriction O P E (includeBase D (skeleton X (p-1))) n

def sectionSequence : Prop :=
  ∃ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O), bounds O ∧
    ∀ (X : TopCat.{u}) [CWStructure X] [Finite (Σ n, Cell X n)] (D E : Sectioned X),
      let T := sectionDiagram O P L D E
      T.Laws ∧ T.Converges


/- The cone is a source representing maps with a chosen trivialization. -/
open Relative in
def relativeModel : Prop :=
  ∀ {X : TopCat.{u}} (D E : Sectioned X) (A : Set X),
    ∃ e : MapRel (obj D A) E ∅ ≃ (Σ f : MapRel D E ∅, Trivialization f A),
      (∀ g z, (e g).1.map z = g.map ((includeBase D A).map z)) ∧
      ∀ g t z, (e g).2.H (t,z) = g.map (cylinder D A (t,z))

def normalizedSequence : Prop :=
  ∃ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O), bounds O ∧
    ∀ {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
      (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (B : BasedSpace.{u}),
      let T := sectionDiagram O P L (stage (tensor (fibreCone p) B) l) (stage (fibreCone q) k)
      T.Laws ∧ T.Converges ∧ ∀ a b : ℤ,
        letI : AddCommGroup (Sections p q k l (b-a) B ∅) := O.group (stage (tensor (fibreCone p) B) (l+(b-a).toNat))
          (stage (fibreCone q) (k+(-(b-a)).toNat)) ∅
        Nonempty (T.total (a-b) ≃+ Sections p q k l (b-a) B ∅)

open FibreCone in
def covariantWitness : Prop :=
  ∃ O : Operations.{u}, bounds O ∧
    ∀ {X : TopCat.{u}} (F D E : Sectioned X) (v : MapRel D E ∅),
      letI := O.group F D ∅
      letI := O.group F E ∅
      ∀ x : Stable F D ∅, O.push F (Set.Subset.refl ∅) v x = 0 ↔
        ∃ (n : ℕ) (f : MapRel (stage F n) (stage D n) ∅)
          (g : MapRel (stage F n).suspend (cone (O.liftMap v n)) ∅)
          (a b : MapRel (stage F n).suspend (stage D n).suspend ∅),
          x = cls (D := F) (E := D) n f ∧ Raises f b ∧ Track a b ∧
          ∀ z, a.map z = (boundary (O.liftMap v n)).map (g.map z)


end IndexGeometry.TOP08.FibreEvaluationSpec
