import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPathFib

noncomputable section
universe u
open P202Specs.Topology Topology
open scoped unitInterval
namespace JointTopology.Homotopy.HPullbackLES.Spec
open HCG HCG.Spec C1_8.Spec C1_5.Spec
variable {U V D : Type u} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace D]
  {a : U} {b : V} {d : D}

def simple {X : Type u} [TopologicalSpace X] (x : X) :=
  Subsingleton (PathComponents X) ∧ Subsingleton (HigherPi 1 X x)

theorem forgetCont {X : Type u} [TopologicalSpace X] : Continuous (forgetK (X := X)) :=
  continuous_from_compactlyGenerated.{u} (id : X → X) fun _ g => g.continuous

abbrev pair (a : U) (b : V) : kProd U V := forgetK.symm (a,b)
def fst (a : U) (b : V) : PointedMap (kProd U V) U (pair a b) a :=
  ⟨⟨_, forgetCont.fst⟩,rfl⟩
def snd (a : U) (b : V) : PointedMap (kProd U V) V (pair a b) b :=
  ⟨⟨_, forgetCont.snd⟩,rfl⟩
def coords (a : U) (b : V) (n : ℕ) :=
  (higherInduced n (fst a b)).prod (higherInduced n (snd a b))

def ends (w : pathSpace D) := pair (forgetK w 0) (forgetK w 1)
def base (d : D) : pathSpace D := forgetK.symm (ContinuousMap.const I d)
variable (f : PointedMap U D a d) (g : PointedMap V D b d)
def along (z : kProd U V) := pair (f.map (forgetK z).1) (g.map (forgetK z).2)
def diff (n : ℕ) (x : HigherPi (n+2) U a × HigherPi (n+2) V b) :=
  (higherInduced (n+1) f x.1)⁻¹ * higherInduced (n+1) g x.2

variable (he : Continuous (ends (D := D))) (ha : Continuous (along f g))
abbrev triples := kPullback (⟨ends,he⟩ : C(pathSpace D,kProd D D))
  (⟨along f g,ha⟩ : C(kProd U V,kProd D D))
def origin : triples f g he ha :=
  forgetK.symm ⟨(base d,pair a b), congrArg₂ pair f.point.symm g.point.symm⟩
def projection : C(triples f g he ha,kProd U V) :=
  ⟨fun z => (forgetK z).val.2,(continuous_subtype_val.comp forgetCont).snd⟩
def onGroups (n : ℕ) := (coords a b n).comp
  (higherInduced n (proj (projection f g he ha) (origin f g he ha)))

def result : Prop :=
  ∀ {U V D : Type u} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace D]
    [Generated U] [Generated V] [Generated D] {a : U} {b : V} {d : D}
    (f : PointedMap U D a d) (g : PointedMap V D b d),
    simple a → simple b → simple d →
    ∃ (he : Continuous (ends (D := D))) (ha : Continuous (along f g)),
    let p : C(pathSpace D,kProd D D) := ⟨ends,he⟩
    let q := projection f g he ha
    let e := origin f g he ha
    ∃ (h₁ : Generated (pathSpace D)) (h₂ : Generated (kProd D D))
      (h₃ : Generated (triples f g he ha)) (h₄ : Generated (kProd U V)),
    letI := h₁
    letI := h₂
    letI := h₃
    letI := h₄
    IsSerreFibration p ∧ IsSerreFibration q ∧
    (∀ n, Function.Bijective (coords a b n)) ∧
    ∃ (L : Comparison p (base d)) (M : Comparison q e)
      (r : PointedMap (F q e) (F p (base d)) (pt q e) (pt p (base d))),
    lifts p (base d) L ∧ lifts q e M ∧
    (∀ z, (r.map z).val = (forgetK z.val).val.1) ∧
    (∀ n, Function.Bijective (higherInduced n r)) ∧
    (∀ n, ∃ θ : HigherPi (n+1) (F p (base d)) (pt p (base d)) ≃* HigherPi (n+2) D d,
      (∀ x, θ (delta p (base d) L n x) =
        (coords d d (n+1) x).1⁻¹ * (coords d d (n+1) x).2) ∧
      ∀ x, θ (higherInduced n r (delta q e M n x)) = diff f g n (coords a b (n+1) x)) ∧
    ((∀ n, Function.Surjective (diff f g n)) →
      simple e ∧ ∀ n, Function.Injective (onGroups f g he ha (n+1)) ∧
      ∀ x, x ∈ Set.range (onGroups f g he ha (n+1)) ↔ diff f g n x = 1)
end JointTopology.Homotopy.HPullbackLES.Spec
