import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StructuredZero

noncomputable section
open Set P202.Cellular
open scoped OnePoint
namespace IndexGeometry.TOP05.Result44Spec
open BordismSpec Result41Spec StructuredZeroSpec

structure Labels where
  K : TopCat.{0}
  compact : CompactSpace K
  haus : T2Space K

attribute [instance] Labels.compact Labels.haus

variable {G : StructureGroup} {n m r q d l : ℕ} {X Y : TopCat.{0}} {K L : Labels}

/-- The zero-padding inclusion of the classifying ambient space. -/
def Include (f : Map G r q d K.K) (g : Map G r (q+l) d K.K) : Prop :=
  ∀ x : V d, (f.f ↑x = (Target G r q K.K).point →
    g.f ↑x = (Target G r (q+l) K.K).point) ∧ (Hit (g.f ↑x) ↔ Hit (f.f ↑x)) ∧
    ∀ m (a : Datum G r m q) (b : Datum G r m (q+l)),
      Carries a b id (fun v => Fin.append v (0 : V l)) →
      ∀ v t, Reads (f.f ↑x) a.plane v t →
        Reads (g.f ↑x) b.plane (Fin.append v (0 : V l)) t

def LabelsMap (u : C(K.K,L.K)) (f : Map G r q d K.K) (g : Map G r q d L.K) : Prop :=
  ∀ x : V d, (f.f ↑x = (Target G r q K.K).point →
    g.f ↑x = (Target G r q L.K).point) ∧ (Hit (g.f ↑x) ↔ Hit (f.f ↑x)) ∧
    ∀ P v t, Reads (f.f ↑x) P v t → Reads (g.f ↑x) P v (u t)

structure Stage (G : StructureGroup) (n : ℕ) (X : TopCat.{0}) where
  labels : Labels
  i : C(labels.K,X)
  r : ℕ
  q : ℕ
  d : ℕ
  size : d = n+r
  ok : Admissible G r q
  rep : Map G r q d labels.K

/-- Use transverse representatives to generate the transition relations.
All based maps and based homotopies are allowed at each stage. -/
inductive Step (G : StructureGroup) (n : ℕ) (X : TopCat.{0}) :
    Stage G n X → Stage G n X → Prop
  | path {K : Labels} {i : C(K.K,X)} {r q d} {h a} {f g : Map G r q d K.K} :
      f.f.HomotopicRel g.f {∞} →
      Step G n X ⟨K,i,r,q,d,h,a,f⟩ ⟨K,i,r,q,d,h,a,g⟩
  | susp {K : Labels} {i : C(K.K,X)} {r q d l} {h a b}
      {f : Map G r q d K.K} {g : Map G (r+l) (q+l) (d+l) K.K} :
      (G = .U → Even l) → Regular f → Susp f g →
      Step G n X ⟨K,i,r,q,d,h,a,f⟩ ⟨K,i,r+l,q+l,d+l,by omega,b,g⟩
  | inc {K : Labels} {i : C(K.K,X)} {r q d l} {h a b}
      {f : Map G r q d K.K} {g : Map G r (q+l) d K.K} :
      (G = .U → Even l) → Regular f → Include f g →
      Step G n X ⟨K,i,r,q,d,h,a,f⟩ ⟨K,i,r,q+l,d,h,b,g⟩
  | label {K L : Labels} {i : C(L.K,X)} {r q d} {h a}
      {f : Map G r q d K.K} {g : Map G r q d L.K} (u : C(K.K,L.K)) :
      Regular f → LabelsMap u f g →
      Step G n X ⟨K,i.comp u,r,q,d,h,a,f⟩ ⟨L,i,r,q,d,h,a,g⟩

abbrev Stem (G : StructureGroup) (n : ℕ) (X : TopCat.{0}) := Quot (Step G n X)
def entry (s : Stage G n X) : Stem G n X := Quot.mk _ s

def Stage.post (s : Stage G n X) (u : C(X,Y)) : Stage G n Y :=
  { s with i := u.comp s.i }

def Pinch (x y z : Stem G n X) : Prop :=
  ∃ (K : Labels) (i : C(K.K,X)) (r q d : ℕ) (h : d = n+r) (a : Admissible G r q) (j : Fin d) (f g p : Map G r q d K.K),
    entry ⟨K,i,r,q,d,h,a,f⟩ = x ∧ entry ⟨K,i,r,q,d,h,a,g⟩ = y ∧
    entry ⟨K,i,r,q,d,h,a,p⟩ = z ∧ ∀ v : V d,
      (0 ≤ v j → f.f ↑v = (Target G r q K.K).point) ∧
      (v j ≤ 0 → g.f ↑v = (Target G r q K.K).point) ∧
      p.f ↑v = if v j < 0 then f.f ↑v else g.f ↑v

def pairLabels (K L : Labels) : Labels :=
  ⟨TopCat.of (K.K × L.K),inferInstanceAs (CompactSpace (K.K × L.K)),
    inferInstanceAs (T2Space (K.K × L.K))⟩

def Block (s : Stage G n X) (t : Stage G m Y)
    (p : Map G (s.r+t.r) (s.q+t.q) (s.d+t.d) (pairLabels s.labels t.labels).K) : Prop :=
  ∀ x : V s.d, ∀ y : V t.d, let z := p.f ↑(Fin.append x y)
    (s.rep.f ↑x = (Target G s.r s.q s.labels.K).point ∨
      t.rep.f ↑y = (Target G t.r t.q t.labels.K).point →
      z = (Target G _ _ (pairLabels s.labels t.labels).K).point) ∧
    ∀ j k (a : Datum G s.r j s.q) (b : Datum G t.r k t.q)
      (c : Datum G (s.r+t.r) (j+k) (s.q+t.q)), OrderedSum a b c rfl rfl →
      ∀ v w u l, Reads (s.rep.f ↑x) a.plane v u → Reads (t.rep.f ↑y) b.plane w l →
        Reads z c.plane (Fin.append v w) (u,l)

def Smash (x : Stem G n X) (y : Stem G m Y)
    (z : Stem G (n+m) (TopCat.of (X × Y))) : Prop :=
  ∃ (s : Stage G n X) (t : Stage G m Y), Even s.r ∧ Even t.r ∧
    entry s = x ∧ entry t = y ∧ ∃ p, Block s t p ∧ ∃ h a,
      entry ⟨pairLabels s.labels t.labels,s.i.prodMap t.i,s.r+t.r,s.q+t.q,s.d+t.d,h,a,p⟩ = z

def correspondence : Prop :=
  ∀ (G : StructureGroup) (_hg : G ≠ .framed),
    ∃ c : ∀ n (X : TopCat.{0}) [T2Space X], Classes G n X ≃ Stem G n X,
      (∀ n (X : TopCat.{0}) [T2Space X] (s : Stage G n X) (A : Cycle G n s.labels.K),
        Regular s.rep → Extracts s.rep A → (c n X).symm (entry s) = cls (relabel s.i A)) ∧
      (∀ n (X : TopCat.{0}) [T2Space X] (K : Labels) (i : C(K.K,X)) (A : Cycle G n K.K),
        0 < A.r → (∃ f : Map G A.r A.q A.d K.K, Collapse A f) ∧
        ∀ f : Map G A.r A.q A.d K.K, Collapse A f →
          c n X (cls (relabel i A)) = entry ⟨K,i,A.r,A.q,A.d,A.size,
            ⟨by assumption,A.fits,A.unitaryStage⟩,f⟩) ∧
      (∀ n (X Y : TopCat.{0}) [T2Space X] [T2Space Y] (u : C(X,Y))
        (s : Stage G n X) p, Pushes u p →
        (c n Y).symm (entry (s.post u)) = p ((c n X).symm (entry s))) ∧
      (∀ n (X : TopCat.{0}) [T2Space X] (A B C : Cycle G n X), Union A B C →
        Pinch (c n X (cls A)) (c n X (cls B)) (c n X (cls C))) ∧
      (∀ n m (X Y : TopCat.{0}) [T2Space X] [T2Space Y] (A : Cycle G n X)
        (B : Cycle G m Y) C, Product A B C →
        Smash (c n X (cls A)) (c m Y (cls B)) (c (n+m) (TopCat.of (X × Y)) (cls C))) ∧
      (∀ n (X : TopCat.{0}) [T2Space X] (x y z w : Stem G n X),
        Pinch x y z → Pinch x y w → z = w) ∧
      ∀ n m (X Y : TopCat.{0}) [T2Space X] [T2Space Y]
        (x : Stem G n X) (y : Stem G m Y) z w, Smash x y z → Smash x y w → z = w


/-- The operations on zero sets, including the product calculation for
transverse representatives at even normal rank. -/
def operationLaw : Prop :=
  ∀ G, ∃ z : ∀ {n} {X : TopCat.{0}}, Stem G n X → Classes G n X,
    (∀ {n} {X : TopCat.{0}} (s : Stage G n X) (A : Cycle G n s.labels.K),
      Regular s.rep → Extracts s.rep A → z (entry s) = cls (relabel s.i A)) ∧
    (∀ {n} {X : TopCat.{0}} (a : Classes G n X → Classes G n X → Classes G n X),
      Adds a → ∀ x y w, Pinch x y w → a (z x) (z y) = z w) ∧
    (∀ {n r q d} {X : TopCat.{0}} (K : Labels) (_ : Fin d) (j : C(K.K,X))
      (h : d = n+r) (a : Admissible G r q) (f g : Map G r q d K.K),
      ∃ w : Stem G n X, Pinch (entry ⟨K,j,r,q,d,h,a,f⟩) (entry ⟨K,j,r,q,d,h,a,g⟩) w) ∧
    ∀ {n m} {X Y : TopCat.{0}} (a : Stage G n X) (b : Stage G m Y) (p : Map G
        (a.r+b.r) (a.q+b.q) (a.d+b.d) (pairLabels a.labels b.labels).K),
      Block a b p → Even a.r → Even b.r → Regular a.rep → Regular b.rep →
      ∀ c : Classes G n X → Classes G m Y → Classes G (n+m) (X × Y), Crosses c →
      ∀ (hd : a.d+b.d = n+m+(a.r+b.r)) (ok : Admissible G (a.r+b.r) (a.q+b.q)),
        c (z (entry a)) (z (entry b)) = z (entry (X := TopCat.of (X × Y)) (n := n+m)
          ⟨pairLabels a.labels b.labels,a.i.prodMap b.i,a.r+b.r,a.q+b.q,a.d+b.d,hd,ok,p⟩)

/-- Labeled collapse for every actual positive-rank normal structure.
Every bordism class can be presented with such data at even rank. -/
def collapseLaw : Prop :=
  ∀ G, G ≠ .framed → ∀ n,
    (∀ (K : Labels) (A : Cycle G n K.K), 0 < A.r →
      ∃ f : Map G A.r A.q A.d K.K, Collapse A f) ∧
    ∀ (X : TopCat.{0}) (x : Classes G n X),
      ∃ (K : Labels) (i : C(K.K,X)) (A : Cycle G n K.K) (f : Map G A.r A.q A.d K.K),
        0 < A.r ∧ Even A.r ∧ cls (relabel i A) = x ∧ Collapse A f

def zeroLaw : Prop :=
  ∀ G n (X : TopCat.{0}), ∃ z : Stem G n X → Classes G n X,
    (∀ (s : Stage G n X) (A : Cycle G n s.labels.K), Regular s.rep → Extracts s.rep A →
      z (entry s) = cls (relabel s.i A)) ∧
    ∀ s : Stage G n X, ∃ (A : Cycle G n s.labels.K) (g : Map G s.r s.q s.d s.labels.K),
      z (entry s) = cls (relabel s.i A) ∧ Collapse A g ∧
      s.rep.f.HomotopicRel g.f {∞} ∧ entry s = entry {s with rep := g}

open JointGeometry.Spectra.Specs ThomLevels ThomRingSpec Sequential SpaceBridge
open scoped unitInterval

def RealModel {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
    {ev : ∀ r N, Frame ℝ r N × JointTopology.Bundles.Frames.Std ℝ r → T r N}
    (A : Tower ℝ T ev) (E : SequentialSpectrum.{0}) : Prop :=
  ∃ (R : ThomRingSpec.Ring A)
    (d : ∀ r, BasedMap (suspension (A.level r)) (A.level (r+1))),
    A.finiteReduction ∧ A.blocks ∧ ThomRingSpec.comparison R ∧ E.obj = ⟨A.level,d⟩ ∧
    ∀ r (t : I), t ≠ 0 → t ≠ 1 → ∀ x,
      d r (suspMk _ t x) = shift R r (chart t) x

def Model (G : StructureGroup) (E : SequentialSpectrum.{0}) : Prop :=
  match G with
  | .framed => False
  | .O => ∃ A : Otower, RealModel A E
  | .SO => ∃ A : SOtower, RealModel A E
  | .U => ∃ (A : Utower) (R : ThomRingSpec.Ring A)
      (d : ∀ r, BasedMap (suspension (suspension (A.level r))) (A.level (r+1))),
      A.finiteReduction ∧ A.blocks ∧ ThomRingSpec.comparison R ∧ interleaves A.level d E ∧
      ∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
        d r (suspMk _ t (suspMk _ u x)) = shift R r ⟨chart t,chart u⟩ x

abbrev StepMaps (E : SequentialSpectrum.{0}) (X : TopCat.{0}) :=
  ∀ r, BasedMap (suspension (smash (E.obj.stage r) (Spaces.plus X)))
    (smash (E.obj.stage (r+1)) (Spaces.plus X))

def tensor (E : SequentialSpectrum.{0}) (X : TopCat.{0}) (d : StepMaps E X) : Spectrum.{0} :=
  ⟨fun r => smash (E.obj.stage r) (Spaces.plus X),d⟩

/-- Compare with the additive stable groups of the sequential Thom model
tensored levelwise with X₊, as in ThomLabelSpec.comparison. -/
def stableComparison : Prop :=
  ∀ G, G ≠ .framed → ∃ E, Model G E ∧
    ∃ (d : ∀ (X : TopCat.{0}) [CWStructure X], StepMaps E X)
      (e : ∀ n (X : TopCat.{0}) [CWStructure X],
        Stem G n X ≃ stablePi (tensor E X (d X)) n),
      (∀ (X : TopCat.{0}) [CWStructure X], ThomLabelSpec.labeled E (Spaces.plus X) (d X)) ∧
      (∀ n (X : TopCat.{0}) [CWStructure X] (x y z : Stem G n X),
        Pinch x y z → e n X z = e n X x + e n X y) ∧
      ∀ (X Y : TopCat.{0}) [CWStructure X] [CWStructure Y] (u : C(X,Y)),
        ∃ F : SpectrumMap (tensor E X (d X)) (tensor E Y (d Y)),
          (∀ r a (x : X), F.level r (smashPoint _ _ a (Sum.inl x)) =
            smashPoint _ _ a (Sum.inl (u x))) ∧
          ∀ n (s : Stage G n X),
            (stablePiFunctor n).map F (e n X (entry s)) = e n Y (entry (s.post u))

def result : Prop := correspondence ∧ stableComparison
end IndexGeometry.TOP05.Result44Spec
