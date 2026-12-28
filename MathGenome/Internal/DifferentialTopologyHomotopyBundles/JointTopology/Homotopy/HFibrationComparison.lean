import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFibrationComparison
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_8
import Batteries.Tactic.OpenPrivate

universe u v
namespace JointTopology.Homotopy.HFibrationComparison
open Function P202Specs.Topology C1_8.Spec HCG HCG.Spec HPi.Spec C1_5.Spec C1_4.Spec
open private moveBij from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws

-- Only group laws are used, including in degree one.
private theorem compareGroups {A F E B : Type u} {A' F' D Y : Type v}
    [Group F] [Group E] [Group B] [Group F'] [Group D] [Group Y]
    (δ : A → F) (i : F →* E) (p : E →* B)
    (δ' : A' → F') (j : F' →* D) (q : D →* Y)
    (a : A → A') (r : F →* F') (k : E →* D) (l : B →* Y)
    (ha : Surjective a) (hr : Bijective r) (hl : Injective l)
    (exF : ∀ x, x ∈ Set.range δ ↔ i x = 1)
    (exE : ∀ x, x ∈ Set.range i ↔ p x = 1)
    (exF' : ∀ x, x ∈ Set.range δ' ↔ j x = 1)
    (exD : ∀ x, x ∈ Set.range j ↔ q x = 1)
    (s₁ : ∀ x, δ' (a x) = r (δ x))
    (s₂ : ∀ x, k (i x) = j (r x))
    (s₃ : ∀ x, q (k x) = l (p x))
    (lift : ∀ y, ∃ x, l (p x) = q y) : Bijective k := by
  constructor
  · apply (injective_iff_map_eq_one k).mpr
    intro x hx
    have h : p x = 1 := hl (by rw [← s₃, hx, map_one, map_one])
    obtain ⟨z,rfl⟩ := (exE x).mpr h
    obtain ⟨w,hw⟩ := (exF' _).mpr ((s₂ z).symm.trans hx)
    obtain ⟨b,rfl⟩ := ha w
    exact (exF z).mp ⟨b,hr.1 ((s₁ b).symm.trans hw)⟩
  · intro y
    obtain ⟨x,hx⟩ := lift y
    obtain ⟨z,hz⟩ := (exD (y * (k x)⁻¹)).mpr (by
      rw [map_mul, map_inv, s₃, hx, mul_inv_cancel])
    obtain ⟨w,rfl⟩ := hr.2 z
    exact ⟨i w * x, by rw [map_mul, s₂, hz, inv_mul_cancel_right]⟩

private theorem weakPointed {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : PointedMap X Y x y) (h : weakEquivalence f.map) (n : ℕ) :
    Bijective (higherInduced n f) := by
  rcases f with ⟨g,rfl⟩
  exact h.2 n x

private theorem connectedFiber {X : Type u} [TopologicalSpace X]
    (h : PathConnectedSpace (K X)) : PathConnectedSpace X := by
  obtain ⟨hc,hw⟩ := HCGMaps.weak X
  exact pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk (forgetK (Classical.choice h.nonempty))⟩,
      hw.1.surjective.subsingleton⟩

private theorem connectedTotal {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [PathConnectedSpace B] (p : C(E,B)) (e : E) [PathConnectedSpace (F p e)]
    (tail : ∀ a, a ∈ Set.range (componentMap (incl (pt p e)).map) ↔
      componentMap p a = ZerothHomotopy.mk (p e)) : PathConnectedSpace E := by
  have hs : Surjective (componentMap (incl (pt p e)).map) :=
    fun a => (tail a).mpr (Subsingleton.elim _ _)
  exact pathConnectedSpace_iff_zerothHomotopy.mpr ⟨⟨ZerothHomotopy.mk e⟩, hs.subsingleton⟩

private theorem forgetWeak {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(K X,K Y)) (g : C(X,Y)) (h : ∀ x, forgetK (f x) = g (forgetK x))
    (hf : weakEquivalence f) : weakEquivalence g := by
  obtain ⟨hx,wx⟩ := HCGMaps.weak X
  obtain ⟨hy,wy⟩ := HCGMaps.weak Y
  let a : C(K X,X) := ⟨forgetK,hx⟩
  let b : C(K Y,Y) := ⟨forgetK,hy⟩
  have eq : b.comp f = g.comp a := ContinuousMap.ext h
  apply HWeakLaws.cancelRight a g wx
  rw [← eq]
  exact (HWeakLaws.twoOfThree f b).1 hf wy

theorem totalWeak : Spec.totalWeak.{u,v} := by
  intro E B D Y _ _ _ _ _ _ _ _ _ _ p q hp hq k l sq wl e cp cq f hf wf
  let d := k e
  let K₁ : PointedMap E D e d := ⟨k,rfl⟩
  let L₁ : PointedMap B Y (p e) (q d) := ⟨l,(sq e).symm⟩
  obtain ⟨L,hL,_,_,_,_,ef,ee,eb,low,_,tail⟩ := C1_8.sequence p hp e
  obtain ⟨M,hM,_,_,_,_,eg,ed,ey,_,_,tail'⟩ := C1_8.sequence q hq d
  obtain ⟨r,hr,si,_,sp,_,sδ,_⟩ := C1_8.natural p q e d L M hL hM K₁ L₁ sq
  have wr : weakEquivalence r.map := forgetWeak f r.map
    (fun x => Subtype.ext ((hf x).trans (hr (forgetK x)).symm)) wf
  let : PathConnectedSpace (F p e) := connectedFiber cp
  let : PathConnectedSpace (F q d) := connectedFiber cq
  let : PathConnectedSpace E := connectedTotal p e tail
  let : PathConnectedSpace D := connectedTotal q d tail'
  constructor
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨ZerothHomotopy.mk e, Subsingleton.elim _ _⟩⟩
  intro n x
  apply moveBij k n (PathConnectedSpace.somePath e x)
  apply compareGroups (delta p e L n) (higherInduced n (incl (pt p e)))
    (higherInduced n (proj p e)) (delta q d M n) (higherInduced n (incl (pt q d)))
    (higherInduced n (proj q d)) (higherInduced (n+1) L₁) (higherInduced n r)
    (higherInduced n K₁) (higherInduced n L₁) (weakPointed L₁ wl _).2
    (weakPointed r wr _) (weakPointed L₁ wl _).1 (ef n) (ee n) (eg n) (ed n)
    (sδ n) (si n) (sp n)
  intro y
  obtain ⟨b,hb⟩ := (weakPointed L₁ wl n).2 (higherInduced n (proj q d) y)
  have lift : b ∈ Set.range (higherInduced n (proj p e)) := by
    cases n with
    | zero => exact (low b).mpr (Subsingleton.elim _ _)
    | succ m =>
      apply (eb m b).mpr
      apply (weakPointed r wr m).1
      rw [map_one, ← sδ, hb]
      exact (ey m _).mp ⟨y,rfl⟩
  obtain ⟨z,hz⟩ := lift
  exact ⟨z, (congrArg (higherInduced n L₁) hz).trans hb⟩

end JointTopology.Homotopy.HFibrationComparison
