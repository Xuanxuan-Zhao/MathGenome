import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreStableCone

noncomputable section
open JointGeometry.Spectra.Specs CategoryTheory AdvancedHomologicalAlgebra
namespace IndexGeometry.TOP08.FibreThomTower
open ThomFamily FibreEvaluationSpec FibreCone FibreStableCone P202.Cellular TOP05.Couples
universe u
variable (O : Operations.{u}) (L : Cancellation O)
variable {D E : Sectioned pt.{u}}

abbrev src (a : ℕ) := stage (atPt (TOP05.Spaces.plus pt.{u})) a
abbrev grp (a b : ℕ) (D : Sectioned pt.{u}) := SectionDegree.ab O (src.{u} a) (stage D b)

def induced (v : MapRel D E ∅) (a b : ℕ) : grp O a b D →+ grp O a b E :=
  post O (src a) (O.liftMap v b)

def align (D : Sectioned pt.{u}) (a b c d : ℕ) (h : SectionDegree.Step a b c d) :
    SectionDegree.ab O (src.{u} a) (stage D b).suspend ≃+ grp O c d D := by
  refine if e : a = c+1 then ?_ else ?_
  · have f : b = d := by unfold SectionDegree.Step at h; omega
    subst a d
    exact L.drop (src c) (stage D b) ∅
  · have f : a = c := by unfold SectionDegree.Step at h; omega
    have g : d = b+1 := by unfold SectionDegree.Step at h; omega
    subst a d
    exact AddEquiv.refl _

def layer (v : MapRel D E ∅) (a b : ℕ) :=
  SectionDegree.ab O (src.{u} a) (cone (O.liftMap v b))

def quotient (v : MapRel D E ∅) (a b : ℕ) : grp O a b E →+ layer O v a b :=
  post O (src a) (incl (O.liftMap v b))

def connecting (v : MapRel D E ∅) (a b c d : ℕ) (h : SectionDegree.Step a b c d) :
    layer O v a b →+ grp O c d D :=
  (align O L D a b c d h).toAddMonoidHom.comp (post O (src a) (boundary (O.liftMap v b)))

variable {X Y : TopCat.{u}} (p : C(Y,X))
def sub {S T : Set X} (h : S ⊆ T) : MapRel (atPt (thomOn p S)) (atPt (thomOn p T)) ∅ := by
  let s : Square (pull p (show C(TopCat.of S,X) from ⟨Subtype.val,continuous_subtype_val⟩))
      (pull p (show C(TopCat.of T,X) from ⟨Subtype.val,continuous_subtype_val⟩)) :=
    ⟨⟨fun z => ⟨(⟨z.val.1.val,h z.val.1.property⟩,z.val.2),z.property⟩,
      (((continuous_subtype_val.comp continuous_subtype_val.fst).subtype_mk _).prodMk
        continuous_subtype_val.snd).subtype_mk _⟩,
      ⟨Set.inclusion h,continuous_subtype_val.subtype_mk _⟩,fun _ => rfl⟩
  exact ptMap s.map

variable [CWStructure X] (k : ℕ)
def advance (r : ℤ) := sub p (show skeleton X (-(r+1)) ⊆ skeleton X (-r) by
  intro x hx
  obtain ⟨n,hn,hc⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨n,hn.trans (by omega),hc⟩)

abbrev pos (n : ℤ) := (-n+(k : ℤ)).toNat
abbrev neg (n : ℤ) := (-(-n+(k : ℤ))).toNat

lemma shifts (n : ℤ) : SectionDegree.Step (pos k n) (neg k n) (pos k (n+1)) (neg k (n+1)) := by
  unfold SectionDegree.Step pos neg
  omega

def diagram : Diagram.{u} where
  D r n := grp O (pos k n) (neg k n) (atPt (thomOn p (skeleton X (-r))))
  E r n := layer O (advance p r) (pos k n) (neg k n)
  i r n := induced O (advance p r) (pos k n) (neg k n)
  j r n := quotient O (advance p r) (pos k n) (neg k n)
  k r n := connecting O L (advance p r) _ _ _ _ (shifts k n)
  total n :=
    letI := O.group (src.{u} (pos k n)) (stage (atPt (space p)) (neg k n)) ∅
    AddCommGrpCat.of (thomPi p k (-n))
  forget r n := induced O (ptMap (thomIn p (skeleton X (-r)))) (pos k n) (neg k n)

structure Laws (T : Diagram.{u}) (dim : ℤ) : Prop where
  ij : ∀ r n, Function.Exact (T.i r n) (T.j r n)
  jk : ∀ r n, Function.Exact (T.j r n) (T.k r n)
  ki : ∀ r n, Function.Exact (T.k r n) (T.i r (n+1))
  compat : ∀ r n x, T.forget r n (T.i r n x) = T.forget (r+1) n x
  full : ∀ r ≤ -dim, ∀ n, Function.Bijective (T.forget r n)
  empty : ∀ r > 0, ∀ n, ∀ x : T.D r n, x = 0

structure ThomTower where
  dim : ℤ
  nonneg : 0 ≤ dim
  covers : ∀ j ≥ dim, ∀ x : X, x ∈ skeleton X j
  laws : Laws (diagram O L p k) dim
  couple : Couple.{u}
  target : Target couple
  pages : Sequence couple
  presents : (diagram O L p k).Presents couple target
  filtration : ∀ r n, ((diagram O L p k).forget r n).range =
    thomFil O p k (-n) (-r)
  limit : ∀ r n, (target.f (r+1) n).range ≤ (target.f r n).range ∧
    ∃ N : ℕ, ∀ t ≥ N,
      ∃ π : (target.f r n).range →+ (pages.page t r n).G, Function.Surjective π ∧
        (∀ x, π x = 0 ↔ x.val ∈ (target.f (r+1) n).range) ∧
        ∀ y hy, π ⟨target.f r n y,y,rfl⟩ = (pages.page t r n).cls (j couple r n y) hy

def result : Prop :=
  ∀ (O : Operations.{u}) (L : Cancellation O), StableConeLaws O L →
    ∀ {X Y : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
      (p : C(Y,X)) (k : ℕ), Nonempty (ThomTower O L p k)
end IndexGeometry.TOP08.FibreThomTower
