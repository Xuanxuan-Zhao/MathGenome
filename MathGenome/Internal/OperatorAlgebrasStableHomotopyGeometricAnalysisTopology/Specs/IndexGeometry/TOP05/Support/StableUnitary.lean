import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SUFamilies

noncomputable section
namespace IndexGeometry.TOP05.StableUnitarySpec
open ThomTowerSpec ThomTowerSpec.Bott ClassicalGroups BundleKSpec
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure Family (x : X) where
  k : ℕ
  pos : 1 ≤ k
  map : C(X,Loops k)
  point : map x = Path.refl _

variable {x : X} {y : Y}
def Family.pull (f : Family x) (h : C(Y,X)) (e : h y = x) : Family y :=
  ⟨f.k,f.pos,f.map.comp h,by simpa [e] using f.point⟩

inductive Step (x : X) : Family x → Family x → Prop
  | homotopy {k} (p : 1 ≤ k) (f g : C(X,Loops k)) (a : f x = Path.refl _)
      (b : g x = Path.refl _) (H : f.Homotopy g) (fixed : ∀ s, H (s,x) = Path.refl _) :
      Step x ⟨k,p,f,a⟩ ⟨k,p,g,b⟩
  | pad (f : Family x) (g : C(X,Loops (f.k+1))) (b : g x = Path.refl _)
      (eq : ∀ z t, (g z t).val.val = block (f.map z t).val 1) :
      Step x f ⟨f.k+1,Nat.succ_pos _,g,b⟩

def StableSUClass (x : X) := Quot (Step x)
def cls (f : Family x) : StableSUClass x := Quot.mk _ f

def SumRep (f g h : Family x) : Prop :=
  ∃ (l : C(X,Loops (f.k+g.k))) (b : l x = Path.refl _),
    h = ⟨_,Nat.le_trans f.pos (Nat.le_add_right _ _),l,b⟩ ∧
    ∀ z t, (l z t).val.val =
      (Matrix.fromBlocks (f.map z t).val.val 0 0 (g.map z t).val.val).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm

variable [CompactSpace X] [T2Space X]
def vanishing (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    AddSubgroup (K0 X) where
  carrier := {a | ∀ (z : X) (q : K0 X →+ K0 Unit),
    BundleGroup.Pulls (ContinuousMap.const Unit z) q → q a = 0}
  zero_mem' _ q _ := map_zero q
  add_mem' ha hb z q h := by rw [map_add,ha z q h,hb z q h,zero_add]
  neg_mem' ha z q h := by rw [map_neg,ha z q h,neg_zero]

abbrev Comparison := ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  (x : X), StableSUClass x ≃ ↥(vanishing X)

def stableClassification : Prop :=
  first → columns → loopFiber → loopLifts →
  classification → naturality → composition →
  ∃ e : Comparison, ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x : X) (f : Family x),
    (∀ a, SUIndex f.map a ↔ (e x (cls f)).val = a) ∧
    (∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      (y : Y) (h : C(Y,X)) (b : h y = x) (q : K0 X →+ K0 Y),
      BundleGroup.Pulls h q → (e y (cls (f.pull h b))).val = q (e x (cls f)).val) ∧
    (∀ g : Family x, (∃ l, SumRep f g l) ∧
      ∀ l, SumRep f g l → e x (cls l) = e x (cls f) + e x (cls g))

def classType := BundleSpec.signature (@StableSUClass)
end IndexGeometry.TOP05.StableUnitarySpec
