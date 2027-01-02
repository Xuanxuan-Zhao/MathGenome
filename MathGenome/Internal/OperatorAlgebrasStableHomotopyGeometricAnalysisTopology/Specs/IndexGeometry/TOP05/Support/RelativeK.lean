import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BundleK

noncomputable section
open scoped unitInterval
namespace IndexGeometry.TOP05.RelativeKSpec
universe u
variable {X : Type u} [TopologicalSpace X] {A : Set X}

/-- Test continuity by maps into the total space. Parameter spaces of the
same universe suffice since the total space itself has that size. -/
structure Family (X : Type u) [TopologicalSpace X] where
  V : X → Type
  [group : ∀ x, AddCommGroup (V x)]
  [mod : ∀ x, Module ℂ (V x)]
  test : ∀ {T : Type u} [TopologicalSpace T] (x : C(T,X)), (∀ t, V (x t)) → Prop

attribute [instance] Family.group Family.mod

def single (E : PlaneBundle ℂ X) : Family X where
  V := E.Fiber
  test x v := Continuous (fun t => E.point (x t) (v t))

/-- Retain product coordinates for a Whitney sum, with the subspace
topology from the product of total spaces. -/
def whitney (E F : Family X) : Family X where
  V x := E.V x × F.V x
  test x v := E.test x (fun t => (v t).1) ∧ F.test x (fun t => (v t).2)

/-- Only actual bundles and finite Whitney sums thereof are admitted. -/
inductive Presented : Family X → Prop
  | atom (E : PlaneBundle ℂ X) : Presented (single E)
  | sum {E F} : Presented E → Presented F → Presented (whitney E F)

variable {Y : Type u} [TopologicalSpace Y]

def Along (E : Family X) (F : Family Y) {B : Type u} [TopologicalSpace B]
    (p : C(B,X)) (q : C(B,Y)) (f : ∀ b, E.V (p b) → F.V (q b)) : Prop :=
  ∀ {T : Type u} [TopologicalSpace T] (b : C(T,B)) (v : ∀ t, E.V (p (b t))),
    E.test (p.comp b) v → F.test (q.comp b) (fun t => f (b t) (v t))

structure Identification (E : Family X) (F : Family Y) {B : Type u} [TopologicalSpace B]
    (p : C(B,X)) (q : C(B,Y)) where
  e : ∀ b, E.V (p b) ≃ₗ[ℂ] F.V (q b)
  cont : Along E F p q (fun b => e b)
  back : Along F E q p (fun b => (e b).symm)

def inc (A : Set X) : C(A,X) := ⟨Subtype.val, continuous_subtype_val⟩

structure Triple (A : Set X) where
  E : Family X
  F : Family X
  even : Presented E
  odd : Presented F
  seam : Identification E F (inc A) (inc A)

def directSum (a b : Triple A) : Triple A where
  E := whitney a.E b.E
  F := whitney a.F b.F
  even := .sum a.even b.even
  odd := .sum a.odd b.odd
  seam := {
    e := fun x => (a.seam.e x).prodCongr (b.seam.e x)
    cont := by
      intro T _ x v h
      exact ⟨a.seam.cont x (fun t => (v t).1) h.1, b.seam.cont x (fun t => (v t).2) h.2⟩
    back := by
      intro T _ x v h
      exact ⟨a.seam.back x (fun t => (v t).1) h.1, b.seam.back x (fun t => (v t).2) h.2⟩ }

def neutral (A : Set X) (D : Family X) (h : Presented D) : Triple A where
  E := D
  F := D
  even := h
  odd := h
  seam := {
    e := fun _ => LinearEquiv.refl ℂ _
    cont := by intro T _ x v h; exact h
    back := by intro T _ x v h; exact h }

def IsRestriction {B : Set Y} (a : Triple A) (b : Triple B)
    (f : C(X,Y)) (hf : Set.MapsTo f A B) : Prop :=
  ∃ (l : Identification a.E b.E (ContinuousMap.id X) f)
    (r : Identification a.F b.F (ContinuousMap.id X) f),
    ∀ (x : A) v, r.e x.val (a.seam.e x v) =
      b.seam.e ⟨f x.val,hf x.property⟩ (l.e x.val v)

def endpoint (X : Type u) [TopologicalSpace X] (t : I) : C(X,X × I) :=
  ⟨fun x => (x,t), continuous_id.prodMk continuous_const⟩

def Homotopic (a b : Triple A) : Prop :=
  ∃ c : Triple ((Prod.fst : X × I → X) ⁻¹' A),
    IsRestriction a c (endpoint X 0) (fun _ h => h) ∧
    IsRestriction b c (endpoint X 1) (fun _ h => h)

inductive Rel : Triple A → Triple A → Prop
  | iso {a b} : IsRestriction a b (ContinuousMap.id X) (fun _ h => h) → Rel a b
  | path {a b} : Homotopic a b → Rel a b
  | stabilize (a : Triple A) (D : Family X) (h : Presented D) :
      Rel a (directSum a (neutral A D h))
  | refl (a) : Rel a a
  | symm {a b} : Rel a b → Rel b a
  | trans {a b c} : Rel a b → Rel b c → Rel a c
  | add {a b c d} : Rel a b → Rel c d → Rel (directSum a c) (directSum b d)

def tripleSetoid (A : Set X) : Setoid (Triple A) :=
  ⟨Rel, Rel.refl, Rel.symm, Rel.trans⟩

def Classes (A : Set X) := Quotient (tripleSetoid A)

def mk (a : Triple A) : Classes A := Quotient.mk _ a

def add : Classes A → Classes A → Classes A :=
  Quotient.lift₂ (fun a b => mk (directSum a b))
    (fun _ _ _ _ h k => Quotient.sound (Rel.add h k))

abbrev relative [CompactSpace X] [T2Space X] (A : Set X) (h : IsClosed A) :=
  BundleKSpec.relative ℂ A h
abbrev negativeOne [CompactSpace X] [T2Space X] (A : Set X) (h : IsClosed A) :=
  BundleKSpec.negative ℂ 1 A h

def ofBundles (E F : PlaneBundle ℂ X)
    (a : Identification (single E) (single F) (inc A) (inc A)) : Triple A :=
  ⟨_,_,.atom E,.atom F,a⟩

/-- Off-diagonal description, with E even. -/
structure OddFamily (E F : PlaneBundle ℂ X) where
  g : E.Metric
  k : F.Metric
  up : E.Hom F
  down : F.Hom E
  adjoint : ∀ x v w, F.inner k x (up.linear x v) w = E.inner g x v (down.linear x w)

variable {E F : PlaneBundle ℂ X}

def operator (D : OddFamily E F) (x : X) :
    E.Fiber x × F.Fiber x →ₗ[ℂ] E.Fiber x × F.Fiber x :=
  ((D.down.linear x).comp (LinearMap.snd ℂ _ _)).prod
    ((D.up.linear x).comp (LinearMap.fst ℂ _ _))

/-- Invertibility as a bundle map over A, with no grading condition
on the inverse. -/
structure InverseOn (D : OddFamily E F) (A : Set X) where
  inv : ∀ x : A, E.Fiber x.val × F.Fiber x.val →ₗ[ℂ] E.Fiber x.val × F.Fiber x.val
  left : ∀ x v, inv x (operator D x.val v) = v
  right : ∀ x v, operator D x.val (inv x v) = v
  cont : Along (whitney (single E) (single F)) (whitney (single E) (single F))
    (inc A) (inc A) (fun x => inv x)

theorem zeroContinuous (D : PlaneBundle ℂ X) (f : C(Y,X)) :
    Continuous (fun y => D.point (f y) 0) := by
  suffices c : Continuous (fun x => D.point x 0) from c.comp f.continuous
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let S : Set X := {y | D.rank y = D.rank x}
  have ho : IsOpen S := (isOpen_discrete ({D.rank x} : Set ℕ)).preimage D.rank.continuous
  have hc : ContinuousOn (fun y => D.point y 0) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let V := D.part (D.rank x)
    have cs : Continuous (fun v : V.Total => (⟨D.rank x,v⟩ : D.Total)) :=
      @continuous_sigmaMk ℕ (fun n => (D.part n).Total) _ (D.rank x)
    refine (cs.comp
      (Bundle.Trivialization.continuous_zeroSection ℂ (F := V.F) (E := V.E))).congr ?_
    rintro ⟨y,h⟩
    change D.rank y = D.rank x at h
    change (⟨D.rank x,⟨⟨y,h⟩,0⟩⟩ : D.Total) = D.point y 0
    generalize D.rank x = n at h ⊢
    subst n
    rfl
  exact hc.continuousAt (ho.mem_nhds (show x ∈ S from rfl))

def block (D : OddFamily E F) (h : InverseOn D A) :
    Identification (single E) (single F) (inc A) (inc A) where
  e x := {
    toLinearMap := D.up.linear x.val
    invFun := fun w => (h.inv x (0,w)).1
    left_inv := by
      intro v
      have e := congrArg Prod.fst (h.left x (v,0))
      change (h.inv x (D.down.linear x.val 0, D.up.linear x.val v)).1 = v at e
      rw [map_zero] at e
      exact e
    right_inv := by
      intro w
      exact congrArg Prod.snd (h.right x (0,w)) }
  cont := by
    intro T _ b v hv
    exact D.up.continuous.comp (show Continuous (fun t => E.point (b t).val (v t)) from hv)
  back := by
    intro T _ b v hv
    have z : Continuous (fun t => E.point (b t).val 0) := by
      exact zeroContinuous E ((inc A).comp b)
    exact (h.cont b (fun t => (0,v t)) ⟨z,hv⟩).1

def ofOdd (D : OddFamily E F) (h : InverseOn D A) : Triple A :=
  ofBundles E F (block D h)
def FamilyValue := @Family.{u}
def FamilyType := BundleSpec.signature (@Family.{u})
def singleType := BundleSpec.signature (@single.{u})
def whitneyType := BundleSpec.signature (@whitney.{u})
def PresentedValue := @Presented.{u}
def PresentedType := BundleSpec.signature (@Presented.{u})
def AlongType := BundleSpec.signature (@Along.{u})
def IdentificationValue := @Identification.{u}
def IdentificationType := BundleSpec.signature (@Identification.{u})
def incType := BundleSpec.signature (@inc.{u})
def TripleValue := @Triple.{u}
def TripleType := BundleSpec.signature (@Triple.{u})
def directSumType := BundleSpec.signature (@directSum.{u})
def neutralType := BundleSpec.signature (@neutral.{u})
def IsRestrictionType := BundleSpec.signature (@IsRestriction.{u})
def endpointType := BundleSpec.signature (@endpoint.{u})
def HomotopicType := BundleSpec.signature (@Homotopic.{u})
def RelValue := @Rel.{u}
def RelType := BundleSpec.signature (@Rel.{u})
def tripleSetoidType := BundleSpec.signature (@tripleSetoid.{u})
def ClassesType := BundleSpec.signature (@Classes.{u})
def mkType := BundleSpec.signature (@mk.{u})
def addType := BundleSpec.signature (@add.{u})
def relativeType := BundleSpec.signature (@relative.{u})
def negativeOneType := BundleSpec.signature (@negativeOne.{u})
def ofBundlesType := BundleSpec.signature (@ofBundles.{u})
def OddFamilyValue := @OddFamily.{u}
def OddFamilyType := BundleSpec.signature (@OddFamily.{u})
def operatorType := BundleSpec.signature (@operator.{u})
def InverseOnValue := @InverseOn.{u}
def InverseOnType := BundleSpec.signature (@InverseOn.{u})
def blockType := BundleSpec.signature (@block.{u})
def ofOddType := BundleSpec.signature (@ofOdd.{u})
end IndexGeometry.TOP05.RelativeKSpec
