import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.WeakEquivalenceThroughSkeleta
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Models

open scoped unitInterval

namespace KTheoryFoundations.Topology

open P202Specs.Topology (cubeMap)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem compactRangeInStage {D : Type*} [TopologicalSpace D] [CompactSpace D]
    {U : ℕ → Set X} (hU : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ U i) (g : C(D, X)) :
    ∃ i, ∀ t, g t ∈ U i := by
  obtain ⟨i, hi⟩ := hU (Set.range g) (isCompact_range g.continuous)
  exact ⟨i, fun t ↦ hi (Set.mem_range_self t)⟩

private theorem pointInStage {U : ℕ → Set X}
    (hU : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ U i) (x : X) :
    ∃ i, x ∈ U i := by
  obtain ⟨i, hi⟩ := hU {x} isCompact_singleton
  exact ⟨i, hi (Set.mem_singleton x)⟩

private def subspaceRestriction (f : C(X, Y)) {U : Set X} {V : Set Y}
    (hf : Set.MapsTo f U V) : C(U, V) :=
  ⟨fun x ↦ ⟨f x, hf x.property⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

private def pathInSubspace {a b : X} (p : Path a b) {U : Set X} {a' b' : U}
    (ha : a = a'.val) (hb : b = b'.val) (hp : ∀ t, p t ∈ U) : Path a' b' where
  toContinuousMap := ⟨fun t ↦ ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩
  source' := Subtype.ext (p.source.trans ha)
  target' := Subtype.ext (p.target.trans hb)

private def cubeInSubspace {N : Type*} {U : Set X} (x : U)
    (a : GenLoop N X x.val) (ha : ∀ t, a t ∈ U) : GenLoop N U x :=
  ⟨⟨fun t ↦ ⟨a t, ha t⟩, a.val.continuous.subtype_mk _⟩,
    fun t ht ↦ Subtype.ext (GenLoop.boundary a t ht)⟩

section Stages

variable (U : ℕ → Set X) (V : ℕ → Set Y) (f : C(X, Y))
  (monoU : Monotone U) (monoV : Monotone V)
  (hU : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ U i)
  (hV : ∀ K : Set Y, IsCompact K → ∃ i, K ⊆ V i)
  (hf : ∀ i, Set.MapsTo f (U i) (V i))

include monoU monoV hU hV in
private theorem componentInjective
    (hStage : ∀ i, Function.Injective (piZeroMap (subspaceRestriction f (hf i)))) :
    Function.Injective (piZeroMap f) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
  change ZerothHomotopy.mk (f x) = ZerothHomotopy.mk (f y) at hab
  have hJoined : Joined (f x) (f y) := Quotient.exact hab
  obtain ⟨p⟩ := hJoined
  obtain ⟨i, hi⟩ := hU ({x} ∪ {y}) (isCompact_singleton.union isCompact_singleton)
  obtain ⟨j, hj⟩ := compactRangeInStage hV p.toContinuousMap
  let k := max i j
  let x' : U k := ⟨x, monoU (le_max_left i j) (hi (Set.mem_union_left _ (Set.mem_singleton x)))⟩
  let y' : U k := ⟨y, monoU (le_max_left i j) (hi (Set.mem_union_right _ (Set.mem_singleton y)))⟩
  let fk := subspaceRestriction f (hf k)
  let p' : Path (fk x') (fk y') :=
    pathInSubspace p rfl rfl (fun t ↦ monoV (le_max_right i j) (hj t))
  have h : ZerothHomotopy.mk x' = ZerothHomotopy.mk y' :=
    hStage k (ZerothHomotopy.sound p')
  exact congrArg (piZeroMap (ContinuousMap.subtypeVal (U k))) h

include hV in
private theorem componentSurjective
    (hStage : ∀ i, Function.Surjective (piZeroMap (subspaceRestriction f (hf i)))) :
    Function.Surjective (piZeroMap f) := by
  intro b
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
  obtain ⟨i, hi⟩ := pointInStage hV y
  obtain ⟨a, ha⟩ := hStage i (ZerothHomotopy.mk ⟨y, hi⟩)
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  exact ⟨ZerothHomotopy.mk x.val, congrArg (piZeroMap (ContinuousMap.subtypeVal (V i))) ha⟩

include monoU monoV hU hV in
private theorem higherInjective (n : ℕ) (x : X)
    (hStage : ∀ i (x' : U i),
      Function.Injective (piSuccMap n (⟨subspaceRestriction f (hf i), rfl⟩ :
        BasedMap x' (subspaceRestriction f (hf i) x')))) :
    Function.Injective (piSuccMap n (⟨f, rfl⟩ : BasedMap x (f x))) := by
  intro A B hAB
  induction A using Quotient.inductionOn with
  | _ a =>
    induction B using Quotient.inductionOn with
    | _ b =>
      let F : BasedMap x (f x) := ⟨f, rfl⟩
      change Quotient.mk _ (cubeMap F a) = Quotient.mk _ (cubeMap F b) at hAB
      have h : GenLoop.Homotopic (cubeMap F a) (cubeMap F b) := Quotient.exact hAB
      obtain ⟨H⟩ := h
      obtain ⟨i, hi⟩ := hU ((Set.range a.val ∪ Set.range b.val) ∪ {x})
        (((isCompact_range a.val.continuous).union (isCompact_range b.val.continuous)).union
          isCompact_singleton)
      obtain ⟨j, hj⟩ := compactRangeInStage hV H.toHomotopy.toContinuousMap
      let k := max i j
      have hSource : (Set.range a.val ∪ Set.range b.val) ∪ {x} ⊆ U k :=
        hi.trans (monoU (le_max_left i j))
      let x' : U k := ⟨x, hSource (Set.mem_union_right _ (Set.mem_singleton x))⟩
      let fk := subspaceRestriction f (hf k)
      let Fk : BasedMap x' (fk x') := ⟨fk, rfl⟩
      let a' := cubeInSubspace x' a
        (fun t ↦ hSource (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_range_self t))))
      let b' := cubeInSubspace x' b
        (fun t ↦ hSource (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_range_self t))))
      have h' : GenLoop.Homotopic (cubeMap Fk a') (cubeMap Fk b') := by
        refine ⟨{
          toFun := fun t ↦ ⟨H t, monoV (le_max_right i j) (hj t)⟩
          continuous_toFun := H.continuous.subtype_mk _
          map_zero_left := fun t ↦ Subtype.ext (H.apply_zero t)
          map_one_left := fun t ↦ Subtype.ext (H.apply_one t)
          prop' := fun s t ht ↦ Subtype.ext (H.eq_fst s ht) }⟩
      have hab : (Quotient.mk _ a' : PiSucc n x') = Quotient.mk _ b' :=
        hStage k x' (Quotient.sound h')
      exact congrArg (piSuccMap n
        (⟨ContinuousMap.subtypeVal (U k), rfl⟩ : BasedMap x' x)) hab

include monoU monoV hU hV in
private theorem higherSurjective (n : ℕ) (x : X)
    (hStage : ∀ i (x' : U i),
      Function.Surjective (piSuccMap n (⟨subspaceRestriction f (hf i), rfl⟩ :
        BasedMap x' (subspaceRestriction f (hf i) x')))) :
    Function.Surjective (piSuccMap n (⟨f, rfl⟩ : BasedMap x (f x))) := by
  intro B
  induction B using Quotient.inductionOn with
  | _ b =>
    obtain ⟨i, hi⟩ := pointInStage hU x
    obtain ⟨j, hj⟩ := compactRangeInStage hV b.val
    let k := max i j
    let x' : U k := ⟨x, monoU (le_max_left i j) hi⟩
    let fk := subspaceRestriction f (hf k)
    let b' := cubeInSubspace (fk x') b (fun t ↦ monoV (le_max_right i j) (hj t))
    obtain ⟨A, hA⟩ := hStage k x' (Quotient.mk _ b')
    induction A using Quotient.inductionOn with
    | _ a =>
      let iu : BasedMap x' x := ⟨ContinuousMap.subtypeVal (U k), rfl⟩
      let iv : BasedMap (fk x') (f x) := ⟨ContinuousMap.subtypeVal (V k), rfl⟩
      exact ⟨Quotient.mk _ (cubeMap iu a), congrArg (piSuccMap n iv) hA⟩

end Stages

/-- The compactness passage for path components and all positive homotopy
groups of the actual subspace restrictions. -/
theorem isWeakEquivalence_of_stages : TopologyModelSpec.weakEquivalenceThroughSkeleta := by
  intro X Y _ _ U V f monoU monoV hU hV hf hStage
  have stage : ∀ i, IsWeakEquivalence (subspaceRestriction f (hf i)) := hStage
  refine ⟨⟨componentInjective U V f monoU monoV hU hV hf (fun i ↦ (stage i).1.1),
    componentSurjective U V f hV hf (fun i ↦ (stage i).1.2)⟩, fun n x ↦ ⟨?_, ?_⟩⟩
  · exact higherInjective U V f monoU monoV hU hV hf n x (fun i x' ↦ (stage i).2 n x' |>.1)
  · exact higherSurjective U V f monoU monoV hU hV hf n x (fun i x' ↦ (stage i).2 n x' |>.2)

end KTheoryFoundations.Topology
