import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSectionModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreStableCone

noncomputable section
open scoped unitInterval
namespace IndexGeometry.TOP08.DestabilizeSpec
open ThomFamily FibreEvaluationSpec SectionModel FibreStableCone
universe u
variable {X U V : TopCat.{u}} {D E : Sectioned X}

def raw (D : Sectioned X) : ℕ → Sectioned X
  | 0 => D
  | n+1 => fibreCone (raw D n).proj

/-- At each step collapse the meridian of the chosen section. -/
structure Comparison (D : Sectioned X) where
  map : ∀ n, Maps (raw D n) (stage D n)
  start : map 0 = ident D
  bottom : ∀ n x, (map (n+1)).map (centre (raw D n).proj x) = (stage D n).suspend.sec x
  side : ∀ n t z, (map (n+1)).map (radius (raw D n).proj (t,z)) =
    (stage D n).latitude (t,(map n).map z)

structure Free (D E : Sectioned X) where
  map : C(D.total,E.total)
  over : ∀ z, E.proj (map z) = D.proj z

def forget (f : Maps D E) : Free D E := ⟨f.map,f.over⟩

def hom (f g : Free D E) : Prop :=
  f.map.HomotopicWith g.map (fun w => ∀ z, E.proj (w z) = D.proj z)

def inverse (f : Free D E) : Prop :=
  ∃ g : Free E D,
    (g.map.comp f.map).HomotopicWith (.id _) (fun w => ∀ z, D.proj (w z) = D.proj z) ∧
    (f.map.comp g.map).HomotopicWith (.id _) (fun w => ∀ z, E.proj (w z) = E.proj z)

abbrev Family (p : C(U,X)) (l : ℕ) := raw (fibreCone p) l
abbrev Norm (p : C(U,X)) (l : ℕ) := stage (fibreCone p) l

variable (p : C(U,X)) (q : C(V,X)) (k l : ℕ)

abbrev Reps := Σ n : ℕ, Free (Family p (l+n)) (Family q (k+n))

inductive Step : Reps p q k l → Reps p q k l → Prop
| track {n f g} : hom f g → Step ⟨n,f⟩ ⟨n,g⟩
| raise {n f g} :
    (∀ x, g.map (centre (Family p (l+n)).proj x) = centre (Family q (k+n)).proj x) →
    (∀ x, g.map ((Family p (l+n+1)).sec x) = (Family q (k+n+1)).sec x) →
    (∀ t z, g.map (radius (Family p (l+n)).proj (t,z)) =
      radius (Family q (k+n)).proj (t,f.map z)) → Step ⟨n,f⟩ ⟨n+1,g⟩

abbrev Classes := Quot (Step p q k l)
abbrev Sections := Stable (Norm p l) (Norm q k) ∅

def onFibre (f : Maps D E) (x : X) : C(fibre D.proj x,fibre E.proj x) :=
  ⟨fun z => ⟨f.map z.val,(f.over _).trans z.property⟩,
    (f.map.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Either sign of unit degree suffices. Test on ordinary top homology
at a positive common rank. -/
def unitDegree (s : Sections p q k l) : Prop :=
  ∃ n, ∃ f : Maps (stage (Norm p l) n) (stage (Norm q k) n),
    cls (D := Norm p l) (E := Norm q k) n f = s ∧ 2 ≤ k+l+n ∧
    ∀ x, Function.Bijective (forward (onFibre f x) (k+l+n : ℤ))

structure Aligned (p : C(U,X)) (l : ℕ) where
  map : ∀ n, Maps (Family p (l+n)) (stage (Norm p l) n)
  initial : ∃ c : Comparison (fibreCone p), map 0 = c.map l
  bottom : ∀ n x, (map (n+1)).map (centre (Family p (l+n)).proj x) =
    (stage (Norm p l) n).suspend.sec x
  side : ∀ n t z, (map (n+1)).map (radius (Family p (l+n)).proj (t,z)) =
    (stage (Norm p l) n).latitude (t,(map n).map z)

def statement : Prop :=
  ∀ {X U V : TopCat.{u}} (p : C(U,X)) (q : C(V,X)) (k l : ℕ),
    FiniteCW X → Spherical p k → Spherical q l →
    ∃ (a : Aligned p l) (b : Aligned q k) (e : Classes p q k l ≃ Sections p q k l),
      (∀ n (f : Free (Family p (l+n)) (Family q (k+n)))
        (g : Maps (stage (Norm p l) n) (stage (Norm q k) n)),
        ((b.map n).map.comp f.map).HomotopicWith (g.map.comp (a.map n).map)
          (fun w => ∀ z, (stage (Norm q k) n).proj (w z) = (Family p (l+n)).proj z) →
        e (Quot.mk _ ⟨n,f⟩) = cls (D := Norm p l) (E := Norm q k) n g) ∧
      ∀ s, unitDegree p q k l s → ∀ m : ℕ,
        ∃ n ≥ m, ∃ f : Free (Family p (l+n)) (Family q (k+n)),
          inverse f ∧ e (Quot.mk _ ⟨n,f⟩) = s

end IndexGeometry.TOP08.DestabilizeSpec
