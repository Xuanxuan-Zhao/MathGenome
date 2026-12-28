import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPathFib

noncomputable section
universe u
namespace JointTopology.Homotopy.HTower.Spec
open HCG.Spec HReplacements.Spec C1_5.Spec ContinuousMap

structure Space where
  carrier : Type u
  [top : TopologicalSpace carrier]
  [gen : CompactlyGeneratedSpace carrier]
  pt : carrier

attribute [instance] Space.top Space.gen

structure Tower where
  obj : ℕ → Space.{u}
  down : ∀ n, basedMap (obj (n+1)).pt (obj n).pt

abbrev Maps (X Y : Tower.{u}) := ∀ n, basedMap (X.obj n).pt (Y.obj n).pt

def Strict {X Y : Tower.{u}} (f : Maps X Y) : Prop :=
  ∀ n x, (Y.down n).val ((f (n+1)).val x) = (f n).val ((X.down n).val x)

structure Stage (A B : Space.{u}) (f : basedMap A.pt B.pt) where
  E : Space.{u}
  j : basedMap B.pt E.pt
  r : basedMap E.pt B.pt
  retract : ∀ y, r.val (j.val y) = y
  deform : HomotopicRel (j.val.comp r.val) (.id E.carrier) {E.pt}
  lift : basedMap A.pt E.pt
  first : ∀ x, r.val (lift.val x) = f.val x
  compare : HomotopicRel (j.val.comp f.val) lift.val {A.pt}

/-- The homeomorphism records the actual mapping-path model, including
the constant section, first coordinate and endpoint projection. -/
def Link {A B A' B' : Space.{u}} {f : basedMap A.pt B.pt} {f' : basedMap A'.pt B'.pt}
    (q : basedMap A'.pt A.pt) (g : basedMap B'.pt B.pt)
    (S : Stage A B f) (T : Stage A' B' f') : Prop :=
  let b := S.j.val.comp g.val
  ∃ p : basedMap T.E.pt S.E.pt,
    IsHurewiczFibration.{u,u,u} p.val ∧
    (∀ x, p.val (T.lift.val x) = S.lift.val (q.val x)) ∧
    (∀ y, p.val (T.j.val y) = b y) ∧
    ∃ e : T.E.carrier ≃ₜ mappingPath b,
      (∀ y, e (T.j.val y) = constantPath b y) ∧
      (∀ z, pathSource b (e z) = T.r.val z) ∧
      ∀ z, pathProj b (e z) = p.val z

def replaceType : Prop :=
  ∀ (X Y : Tower.{u}) (f : Maps X Y),
    (∀ n, HomotopyRel ((Y.down n).val.comp (f (n+1)).val)
      ((f n).val.comp (X.down n).val) {(X.obj (n+1)).pt}) →
    ∃ S : ∀ n, Stage (X.obj n) (Y.obj n) (f n),
      (∃ e : (Y.obj 0).carrier ≃ₜ (S 0).E.carrier,
        (∀ y, e y = (S 0).j.val y) ∧ ∀ x, (S 0).lift.val x = e ((f 0).val x)) ∧
      (∀ n, Link (X.down n) (Y.down n) (S n) (S (n+1))) ∧
      (Strict f → ∀ n x, (S n).lift.val x = (S n).j.val ((f n).val x))

end JointTopology.Homotopy.HTower.Spec
