import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomSuspensionGroups

noncomputable section
open CategoryTheory HomologicalComplex JointGeometry.Spectra.Specs P202.Cellular
open P202Specs.SingularChains IndexGeometry.TOP05
namespace IndexGeometry.TOP08.CollapseOrientationSpec
open ThomFamily FibreEvaluationSpec SectionModel CollapseDualitySpec
universe u
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X A : TopCat.{u}} {k : ℕ}

structure Integral (X : TopCat.{u}) (n : ℕ) where
  e : PDSpec.Absolute X n ≃+ H X n
  chain : ∀ c : PDSpec.cycles (X := X) ∅ n,
    let K := OrdinarySpec.sing.obj X
    ∃ b : K.cycles n, (ordinaryNonnegativeIso ℤ ℤ X n).hom.hom ((K.iCycles n).hom b) = c.val ∧
      (K.homologyπ n).hom b = e (PDSpec.cls c)

structure Thom (k : ℕ) where
  T : ThomSuspensionSpec.Thom.{u} k
  fibre : ∀ (P : Oriented.{u} k) (x : P.base),
    push (includePoint P.proj x).map (0 + (k : ℤ)) ≫ (T P 0).hom =
      eqToHom (congrArg (R (space (atPoint P.proj x))) (zero_add (k : ℤ))) ≫
      (P.orientation.localIso x).hom ≫ forward (includePoint P.proj x).base 0
  natural : ∀ (P Q : Oriented.{u} k) (s : Square P.proj Q.proj),
    ThomSuspensionSpec.positive P Q s → ∀ i : ℤ,
      push s.map (i+k) ≫ (T Q i).hom = (T P i).hom ≫ forward s.base i

def iter (U : BasedSpace.{u}) : ℕ → BasedSpace.{u}
| 0 => U
| j+1 => suspension (iter U j)

structure Steps (U : BasedSpace.{u}) where
  δ : ∀ j (i : ℤ), R (iter U (j+1)) (i+1) ≅ R (iter U j) i
  cone : ∀ j (i : ℤ),
    let V := iter U j
    let f := BasedMap.id V
    let S := OrdinarySpec.coneSeq f
    ∃ (b : BasedMap (mappingCone f) (suspension V))
      (q : S.X₃ ⟶ OrdinarySpec.red (suspension V)) (h : S.ShortExact),
      CofiberSpec.Boundary f b ∧ S.g ≫ q = OrdinarySpec.push b ∧
      IsIso (homologyMap q (i+1)) ∧
      homologyMap q (i+1) ≫ (δ j i).hom = h.δ (i+1) i (by simp)

variable {U V : BasedSpace.{u}}
def shift (s : Steps U) (i : ℤ) : ∀ j : ℕ, R (iter U j) (i+j) ≅ R U i
| 0 => eqToIso (congrArg (R U) (by simp : i + ((0 : ℕ) : ℤ) = i))
| j+1 => eqToIso (congrArg (R (iter U (j+1)))
    (show i + ((j+1 : ℕ) : ℤ) = i+j+1 by omega)) ≪≫ s.δ j (i+j) ≪≫ shift s i j

structure Frame (U V : BasedSpace.{u}) where
  e : U ≃ₜ V
  base : e U.point = V.point

def Frame.map (f : Frame U V) : BasedMap U V := ⟨⟨f.e,f.e.continuous⟩,f.base⟩
def Frame.back (f : Frame U V) : BasedMap V U :=
  ⟨⟨f.e.symm,f.e.symm.continuous⟩,f.e.symm_apply_eq.mpr f.base.symm⟩

structure Tower (U : BasedSpace.{u}) (D : Sectioned pt.{u}) where
  step : Steps U
  frame : ∀ j, Frame (iter U j) (pointed (stage D j))
  lat : ∀ j t x, (frame (j+1)).e (suspMk (iter U j) t x) =
    (stage D j).latitude (t,(frame j).e x)

abbrev zeroSphere := Spaces.plus pt.{u}
structure Source where
  gen : R zeroSphere.{u} 0
  generates : Function.Bijective (fun r : ℤ => r • gen)
  tower : Tower zeroSphere.{u} (atPt zeroSphere)
  start : ∀ x, (tower.frame 0).e x = x
  stable : ∀ d, Tower (iter zeroSphere.{u} d) (sphere d)
  agree : ∀ d x, ((stable d).frame 0).e x = (tower.frame d).e x

def Source.generator (s : Source.{u}) (d m : ℕ) :=
  (push ((s.stable d).frame m).map ((d : ℤ)+m)).hom
    ((shift (s.stable d).step d m).inv.hom
      ((eqToIso (congrArg (R (iter zeroSphere d)) (zero_add (d : ℤ)))).hom.hom
        ((shift s.tower.step 0 d).inv.hom s.gen)))

abbrev family (p : C(A,X)) (l : ℕ) := stage (fibreCone p) l
structure Target (p : C(A,X)) where
  step : Steps (space p)
  e : ∀ j, Frame (iter (space p) j) (family p j).reduced
  center : ∀ x, (e 0).e (coneInclusion (plusMap p) (.inl x)) = (fibreCone p).collapse (centre p x)
  radial : ∀ t a, (e 0).e (coneCylinder (plusMap p) (t,.inl a)) =
    (fibreCone p).collapse (radius p (t,a))
  lat : ∀ j t (z : (family p j).total), (e (j+1)).e
    (suspMk (iter (space p) j) t ((e j).e.symm ((family p j).collapse z))) =
    (family p j).suspend.collapse ((family p j).latitude (t,z))
  stable : ∀ l, Tower (iter (space p) l) (FilteredPairing.R (family p l))
  agree : ∀ l x, ((stable l).frame 0).e x = (e l).e x

structure Data (P : Oriented.{u} k) (n : ℕ) where
  integral : Integral P.base n
  thom : Thom.{u} k
  src : Source.{u}
  tgt : Target P.proj

variable {P : Oriented.{u} k} {n : ℕ}
abbrev RepMap (P : Oriented.{u} k) (n l m : ℕ) :=
  Maps (stage (sphere (n+k+l)) m) (reducedStage (family P.proj l) m)

def image (C : Data P n) (l m : ℕ) (v : RepMap P n l m) : PDSpec.Absolute P.base n :=
  let d := n+k+l
  let b := (push (underlying v) ((d : ℤ)+m)).hom (C.src.generator d m)
  let r := (push ((C.tgt.stable l).frame m).back ((d : ℤ)+m)).hom b
  let y := (shift (C.tgt.stable l).step d m).hom.hom r
  let h : (d : ℤ) = (n : ℤ)+k+l := by dsimp [d]
  let w := (eqToIso (congrArg (R (iter (space P.proj) l)) h)).hom.hom y
  C.integral.e.symm ((C.thom.T P n).hom.hom ((shift C.tgt.step (n+k : ℤ) l).hom.hom w))

abbrev Collapse (P : Oriented.{u} k) (n l : ℕ) := classes (family P.proj l) (n+k+l)
abbrev repClass (l m : ℕ) (v : RepMap P n l m) : Collapse P n l :=
  cls (D := sphere (n+k+l)) (E := FilteredPairing.R (family P.proj l)) m v

def Normalized (C : Data P n) (l : ℕ) (a : Collapse P n l)
    (z : PDSpec.Absolute P.base n) : Prop :=
  ∃ (m : ℕ) (v : RepMap P n l m), a = repClass (P := P) (n := n) l m v ∧ image C l m v = z

abbrev NormalizedType := {k : ℕ} → {P : Oriented.{u} k} → {n : ℕ} → Data P n →
  (l : ℕ) → Collapse P n l → PDSpec.Absolute P.base n → Prop

def compatible (C : Data P n) : Prop :=
  ∀ l m r (v : RepMap P n l m) (w : RepMap P n l r),
    repClass (P := P) (n := n) l m v = repClass (P := P) (n := n) l r w →
      image C l m v = image C l r w

def bundle [CWStructure X] (n : ℕ) (z : PDSpec.Absolute X n)
    (h : PDSpec.finiteComplex.{u,u} X n z) (p : C(A,X)) (k : ℕ)
    (s : Spherical p k) (o : Orientation p k) : Oriented k :=
  ⟨A,X,p,⟨inferInstance,h.1⟩,s,o⟩

def normalization : Prop :=
  ∀ {X A : TopCat.{u}} [CWStructure X] [ConnectedSpace X] (n : ℕ)
    (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
    (p : C(A,X)) (k : ℕ) (s : Spherical p k) (o : Orientation p k),
    let P := bundle n z h p k s o
    (∃ C : Data P n, compatible C) ∧ ∀ C : Data P n,
      ∀ (l : ℕ) (a : Collapse P n l),
        (Normalized C l a z → topOnto (family p l) (n+k+l) a) ∧
        (topOnto (family p l) (n+k+l) a →
          ∃ w : PDSpec.cycles (X := X) ∅ n,
            (PDSpec.cls w = z ∨ PDSpec.cls w = -z) ∧
            PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w) ∧ Normalized C l a (PDSpec.cls w))

end IndexGeometry.TOP08.CollapseOrientationSpec
