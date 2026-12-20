import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Core.PrincipalGluing

open Set
open Specs.Geo0702.Core.Principal
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ProductData
open _root_.SmoothManifolds.LieBracketData

universe u
variable {I M N G P Q : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace G] [Group G] [TopologicalSpace P] [TopologicalSpace Q]

structure Cover (I M : Type u) [TopologicalSpace M] where
  U : I → Set M
  isOpen_U : ∀ i, IsOpen (U i)
  covers : ∀ x : M, ∃ i, x ∈ U i

/-- The convention is s_j = s_i g_ij, and j-coordinates are sent to
i-coordinates by left multiplication by g_ij. -/
structure Cocycle (U : Cover I M) (G : Type u) [Group G] [TopologicalSpace G] where
  g : (i j : I) → ↥(U.U i ∩ U.U j) → G
  one : ∀ i x (hi : x ∈ U.U i), g i i ⟨x, hi, hi⟩ = 1
  mul : ∀ i j k x (hi : x ∈ U.U i) (hj : x ∈ U.U j) (hk : x ∈ U.U k),
    g i j ⟨x, hi, hj⟩ * g j k ⟨x, hj, hk⟩ = g i k ⟨x, hi, hk⟩
  continuous_g : ∀ i j, Continuous (g i j)

variable {U : Cover I M}

structure Charts (U : Cover I M) (B : PrincipalBundle G M P) where
  chart : I → PrincipalChart B.proj B.action
  mem_charts : ∀ i, chart i ∈ B.charts
  baseSet_eq : ∀ i, (chart i).baseSet = U.U i

variable {B : PrincipalBundle G M P} {D : PrincipalBundle G M Q}

def Charts.point (A : Charts U B) (i : I) (x : U.U i) (v : G) : P :=
  ((A.chart i).trivialization.symm (⟨x.val, (by rw [A.baseSet_eq i]; exact x.property)⟩, v)).val

theorem Charts.proj_point (A : Charts U B) (i : I) (x : U.U i) (v : G) :
    B.proj (A.point i x v) = x.val := by
  simpa [point] using
    ((A.chart i).over_base ((A.chart i).trivialization.symm
      (⟨x.val, (by rw [A.baseSet_eq i]; exact x.property)⟩, v))).symm

def Charts.coord (A : Charts U B) (i : I) (p : P) (hp : B.proj p ∈ U.U i) : G :=
  ((A.chart i).trivialization ⟨p, (by change B.proj p ∈ (A.chart i).baseSet; rw [A.baseSet_eq i]; exact hp)⟩).2

def Charts.Realizes (A : Charts U B) (C : Cocycle U G) : Prop :=
  ∀ i j x (hi : x ∈ U.U i) (hj : x ∈ U.U j) (v : G),
    A.coord i (A.point j ⟨x, hj⟩ v) ((A.proj_point j ⟨x, hj⟩ v).symm ▸ hi) =
      C.g i j ⟨x, hi, hj⟩ * v

def Cover.pull (U : Cover I M) (f : N → M) (hf : Continuous f) : Cover I N where
  U i := f ⁻¹' U.U i
  isOpen_U i := (U.isOpen_U i).preimage hf
  covers x := U.covers (f x)

def Cocycle.pull (C : Cocycle U G) (f : N → M) (hf : Continuous f) :
    Cocycle (U.pull f hf) G where
  g i j x := C.g i j ⟨f x.val, x.property.1, x.property.2⟩
  one i x h := C.one i (f x) h
  mul i j k x hi hj hk := C.mul i j k (f x) hi hj hk
  continuous_g i j := (C.continuous_g i j).comp ((hf.comp continuous_subtype_val).subtype_mk _)

def Charts.pull (A : Charts U B) (f : N → M) (hf : Continuous f) :
    Charts (U.pull f hf) (pullback B f hf) where
  chart i := pullbackChart B f hf (A.chart i)
  mem_charts i := ⟨A.chart i, A.mem_charts i, rfl⟩
  baseSet_eq i := congrArg (f ⁻¹' ·) (A.baseSet_eq i)

def Compatible (C E : Cocycle U G) (a : (i : I) → U.U i → G) : Prop :=
  ∀ i j x (hi : x ∈ U.U i) (hj : x ∈ U.U j),
    a i ⟨x, hi⟩ * C.g i j ⟨x, hi, hj⟩ = E.g i j ⟨x, hi, hj⟩ * a j ⟨x, hj⟩

def topologicalGluingType : Prop :=
  ∀ {I M G : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {U : Cover I M} (C : Cocycle U G),
    ∃ (P : Type u) (t : TopologicalSpace P),
      letI := t
      ∃ (B : PrincipalBundle G M P) (A : Charts U B), A.Realizes C ∧
        (T2Space M → T2Space G → T2Space P) ∧
        (SecondCountableTopology M → SecondCountableTopology G → SecondCountableTopology P)

def arbitraryPresentationType : Prop :=
  ∀ {I M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {U : Cover I M} {B : PrincipalBundle G M P} (A : Charts U B),
    ∃ C : Cocycle U G, A.Realizes C

def changeOfSectionsType : Prop :=
  ∀ {I M G P Q : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] [TopologicalSpace Q] {U : Cover I M}
    {B : PrincipalBundle G M P} {D : PrincipalBundle G M Q}
    (A : Charts U B) (F : Charts U D) (C E : Cocycle U G)
    (_hA : A.Realizes C) (_hF : F.Realizes E) (a : (i : I) → U.U i → G),
    ((∀ i, Continuous (a i)) ∧ Compatible C E a) ↔
      ∃ φ : PrincipalIso B D, ∀ i x v,
        φ.toHomeomorph (A.point i x v) = F.point i x (a i x * v)

def pullbackPresentationType : Prop :=
  ∀ {I M N G P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace G]
    [Group G] [TopologicalSpace P] {U : Cover I M} {B : PrincipalBundle G M P}
    (A : Charts U B) (C : Cocycle U G), A.Realizes C →
      ∀ (f : N → M) (hf : Continuous f), (A.pull f hf).Realizes (C.pull f hf)

variable {n d : ℕ} {a : ModelKind} {S : SmoothManifold n a M}
  {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}

def Cocycle.IsSmooth (C : Cocycle U G) (S : SmoothManifold n a M)
    (L : SmoothManifold d .euclidean G) : Prop :=
  ∀ i j, IsSmoothMap (openManifold S (U.U i ∩ U.U j)
    ((U.isOpen_U i).inter (U.isOpen_U j))) L (C.g i j)

def smoothGluingType : Prop :=
  ∀ {I M G : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    {n d : ℕ} {a : ModelKind} {S : SmoothManifold n a M}
    {L : SmoothManifold d .euclidean G} (H : LieGroupStructure L)
    {U : Cover I M} (C : Cocycle U G), C.IsSmooth S L →
    ∃ (P : Type u) (t : TopologicalSpace P),
      letI := t
      ∃ (B : SmoothPrincipalBundle S L H P) (A : Charts U B.toPrincipalBundle),
        A.Realizes C

def smoothChangeOfSectionsType : Prop :=
  ∀ {I M G P Q : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] [TopologicalSpace Q] {U : Cover I M}
    {n d : ℕ} {k : ModelKind} {S : SmoothManifold n k M}
    {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    {B : SmoothPrincipalBundle S L H P} {D : SmoothPrincipalBundle S L H Q}
    (A : Charts U B.toPrincipalBundle) (F : Charts U D.toPrincipalBundle)
    (C E : Cocycle U G) (_hA : A.Realizes C) (_hF : F.Realizes E)
    (a : (i : I) → U.U i → G),
    ((∀ i, IsSmoothMap (openManifold S (U.U i) (U.isOpen_U i)) L (a i)) ∧
      Compatible C E a) ↔
    ∃ φ : SmoothPrincipalIso B D, ∀ i x v,
      φ.toHomeomorph (A.point i x v) = F.point i x (a i x * v)

def smoothPullbackPresentationType : Prop :=
  ∀ {I M N G P : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace G] [Group G] [TopologicalSpace P] {U : Cover I M}
    {n d m : ℕ} {a b : ModelKind} {S : SmoothManifold n a M}
    {T : SmoothManifold m b N} {L : SmoothManifold d .euclidean G}
    {H : LieGroupStructure L} (B : SmoothPrincipalBundle S L H P)
    (A : Charts U B.toPrincipalBundle) (C : Cocycle U G) (_hC : C.IsSmooth S L)
    (_hA : A.Realizes C) (f : N → M) (hf : Continuous f), IsSmoothMap T S f →
      (C.pull f hf).IsSmooth T L ∧ Nonempty (SmoothPrincipalPullback B T f hf)


/-- Use any prescribed family of trivializations of the same bundle operations. -/
def withCharts (B : PrincipalBundle G M P) (U : Cover I M)
    (c : I → PrincipalChart B.proj B.action) (h : ∀ i, (c i).baseSet = U.U i) :
    PrincipalBundle G M P :=
  { B with
    charts := range c
    covers := fun x => by
      obtain ⟨i, hi⟩ := U.covers x
      exact ⟨c i, mem_range_self i, (h i).symm ▸ hi⟩ }

def prescribedCharts (B : PrincipalBundle G M P) (U : Cover I M)
    (c : I → PrincipalChart B.proj B.action) (h : ∀ i, (c i).baseSet = U.U i) :
    Charts U (withCharts B U c h) :=
  ⟨c, fun i => mem_range_self i, h⟩

def prescribedPresentationType : Prop :=
  ∀ {I M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] (U : Cover I M) (B : PrincipalBundle G M P)
    (c : I → PrincipalChart B.proj B.action) (h : ∀ i, (c i).baseSet = U.U i),
    ∃ C : Cocycle U G, (prescribedCharts B U c h).Realizes C

def isoLocalFunctionsType : Prop :=
  ∀ {I M G P Q : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] [TopologicalSpace Q] {U : Cover I M}
    {B : PrincipalBundle G M P} {D : PrincipalBundle G M Q}
    (A : Charts U B) (F : Charts U D) (C E : Cocycle U G)
    (_hA : A.Realizes C) (_hF : F.Realizes E) (φ : PrincipalIso B D),
    ∃ a : (i : I) → U.U i → G, (∀ i, Continuous (a i)) ∧ Compatible C E a ∧
      ∀ i x v, φ.toHomeomorph (A.point i x v) = F.point i x (a i x * v)

def smoothPresentationType : Prop :=
  ∀ {I M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {U : Cover I M} {n d : ℕ} {k : ModelKind}
    {S : SmoothManifold n k M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    {B : SmoothPrincipalBundle S L H P} (A : Charts U B.toPrincipalBundle),
    ∃ C : Cocycle U G, A.Realizes C ∧ C.IsSmooth S L

def smoothIsoLocalFunctionsType : Prop :=
  ∀ {I M G P Q : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] [TopologicalSpace Q] {U : Cover I M}
    {n d : ℕ} {k : ModelKind} {S : SmoothManifold n k M}
    {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    {B : SmoothPrincipalBundle S L H P} {D : SmoothPrincipalBundle S L H Q}
    (A : Charts U B.toPrincipalBundle) (F : Charts U D.toPrincipalBundle)
    (C E : Cocycle U G) (_hA : A.Realizes C) (_hF : F.Realizes E)
    (φ : SmoothPrincipalIso B D),
    ∃ a : (i : I) → U.U i → G,
      (∀ i, IsSmoothMap (openManifold S (U.U i) (U.isOpen_U i)) L (a i)) ∧
      Compatible C E a ∧
      ∀ i x v, φ.toHomeomorph (A.point i x v) = F.point i x (a i x * v)

end Specs.Geo0702.Core.PrincipalGluing
