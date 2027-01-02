import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Basic

noncomputable section
open scoped unitInterval Topology
open TopologicalSpace
namespace IndexGeometry.TOP05.Barratt

/- Drinfeld's finite subdivision definition of realization (§1, (1.1)-(1.6)).
For the chaotic nerve the functor on components is just a word of labels.
Take right continuous representatives on [0,1). Each cons adds one cut.
Cuts c₁,...,cₙ give simplex coordinates max(c₁,...,cᵢ), a continuous
retraction onto the ordered simplex. Thus the plots below test exactly
the final topology from simplices. Zero lengths disappear and repeated
labels merge by function equality. -/
abbrev Time := {t : I // t < 1}

inductive Plot {S : Type} [TopologicalSpace S] {A : Type} :
    (S → Time → A) → Prop
  | last (a : A) : Plot (fun _ _ => a)
  | cons (a : A) (c : C(S,I)) {f : S → Time → A} (h : Plot f) :
      Plot (fun s t => if t.val < c s then a else f s t)

@[ext] structure Realization (A : Type) where
  atTime : Time → A
  finite : Plot (fun _ : Unit => atTime)

variable {A B D : Type}

def vertex (a : A) : Realization A := ⟨fun _ => a, .last a⟩

instance : TopologicalSpace (Realization A) where
  IsOpen U := ∀ (S : CompHaus.{0}) (f : S → Realization A),
    Plot (fun s => (f s).atTime) → IsOpen (f ⁻¹' U)
  isOpen_univ := fun _ _ _ => isOpen_univ
  isOpen_inter _ _ h k S f p := (h S f p).inter (k S f p)
  isOpen_sUnion U h S f p := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun u hu => h u hu S f p

/-- Input labels in output order, i.e. the inverse permutation on Fin r. -/
@[ext] structure Word (A : Type) where
  labels : List A
  once : labels.Nodup
  full : ∀ a, a ∈ labels

abbrev E (A : Type) := Realization (Word A)
def unit : E Unit := vertex ⟨[()], by simp, by simp⟩

def left (A : Type) : (Σ _ : Unit, A) ≃ A :=
  ⟨Sigma.snd, fun a => ⟨(),a⟩, by rintro ⟨⟨⟩,a⟩; rfl, fun _ => rfl⟩
def right (A : Type) : (Σ _ : A, Unit) ≃ A :=
  ⟨Sigma.fst, fun a => ⟨a,()⟩, by rintro ⟨a,⟨⟩⟩; rfl, fun _ => rfl⟩

structure Operations where
  rename : {A B : Type} → (A ≃ B) → E A → E B
  sub : {A : Type} → [Finite A] → {B : A → Type} →
    E A → (∀ a, E (B a)) → E (Sigma B)

def act (o : Operations) (x : E A) (g : Equiv.Perm A) := o.rename g.symm x

structure Laws (o : Operations) : Prop where
  relabel : ∀ {A B : Type} (e : A ≃ B) (x : E A) t,
    ((o.rename e x).atTime t).labels = (x.atTime t).labels.map e
  blocks : ∀ {A : Type} [Finite A] {B : A → Type} (x : E A) (y : ∀ a, E (B a)) t,
    ((o.sub x y).atTime t).labels =
      (x.atTime t).labels.flatMap fun a => ((y a).atTime t).labels.map (Sigma.mk a)
  continuousRename : ∀ {A B : Type} (e : A ≃ B), Continuous (o.rename e)
  continuousSub : ∀ {A : Type} [Finite A] {B : A → Type},
    Continuous[TopologicalSpace.compactlyGenerated.{0} (E A × (∀ a, E (B a))), inferInstance]
      (fun z : E A × (∀ a, E (B a)) => o.sub z.1 z.2)
  identity : ∀ {A : Type} (x : E A), o.rename (Equiv.refl A) x = x
  compose : ∀ {A B D : Type} (e : A ≃ B) (f : B ≃ D) (x : E A),
    o.rename f (o.rename e x) = o.rename (e.trans f) x
  free : ∀ {A : Type} (x : E A) (g : Equiv.Perm A), act o x g = x → g = 1
  equivariant : ∀ {A D : Type} [Finite A] [Finite D] {B : A → Type} {F : D → Type}
    (e : A ≃ D) (f : ∀ a, B a ≃ F (e a)) (x : E A) (y : ∀ a, E (B a)) (z : ∀ d, E (F d)),
    (∀ a, o.rename (f a) (y a) = z (e a)) →
    o.rename (Equiv.sigmaCongr e f) (o.sub x y) = o.sub (o.rename e x) z
  leftUnit : ∀ {A : Type} (x : E A), o.rename (left A) (o.sub unit (fun _ => x)) = x
  rightUnit : ∀ {A : Type} [Finite A] (x : E A),
    o.rename (right A) (o.sub x (fun _ => unit)) = x
  assoc : ∀ {A : Type} [Finite A] {B : A → Type} [∀ a, Finite (B a)]
    {F : ∀ a, B a → Type} (x : E A) (y : ∀ a, E (B a)) (z : ∀ a b, E (F a b)),
    o.rename (Equiv.sigmaAssoc F) (o.sub (o.sub x y) (fun p => z p.1 p.2)) =
      o.sub x (fun a => o.sub (y a) (z a))

def Expected : Prop :=
  (∃ o : Operations, Laws o) ∧
  (∀ A : Type, UCompactlyGeneratedSpace.{0} (E A) ∧ T2Space (E A)) ∧
  (∀ A : Type, Finite A → ContractibleSpace (E A)) ∧
  Nonempty (Unique (E (Fin 0))) ∧
  (∀ r, Nonempty (Word (Fin r) ≃ Equiv.Perm (Fin r)))

end IndexGeometry.TOP05.Barratt
