import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OKA
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ProperImmersion
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.Algebra.Category.Ring.Limits

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology
universe u
namespace FourVolumes.AN05
namespace ProperImmersion
set_option maxHeartbeats 1000000
variable {X Y : TopCat.{u}} {A : ComplexSpace X} {B : ComplexSpace Y}

/-- Embedded charts give countable neighborhood bases, so the compact-preimage
criterion applies without global countability. -/
lemma closed (f : HolomorphicMorphism A B)
    (hp : ∀ K : Set Y, IsCompact K → IsCompact (f.map ⁻¹' K))
    (hi : Function.Injective f.map) : IsClosedEmbedding f.map := by
  let := B.hausdorff
  have : FirstCountableTopology Y := by
    constructor
    intro y
    obtain ⟨n,e,hy⟩ := B.cover y
    have := e.embedding.firstCountableTopology
    have h := e.domain.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨y,hy⟩
    rw [← show _ = 𝓝 y from h]
    infer_instance
  have p : IsProperMap f.map :=
    isProperMap_iff_isCompact_preimage.mpr ⟨f.map.hom.continuous,fun {_} => hp _⟩
  exact .of_continuous_injective_isClosedMap f.map.hom.continuous hi p.isClosedMap

lemma full (f : HolomorphicMorphism A B) (V : Opens Y) (a : Scalars B.ring V) :
    chartPull f V _ le_rfl a = f.pull.hom.app (op V) a := by
  unfold chartPull
  exact congrArg (fun g : Scalars A.ring ((Opens.map f.map).obj V) ⟶
    Scalars A.ring ((Opens.map f.map).obj V) => g (f.pull.hom.app (op V) a))
    (A.ring.obj.map_id _)

lemma emptyEq (f : HolomorphicMorphism A B) (V : Opens Y)
    (h : ∀ x, f.map x ∉ V) (a b : Scalars (directImage f.map A.ring) V) : a = b := by
  apply TopCat.Presheaf.section_ext A.ring ((Opens.map f.map).obj V)
  exact fun x hx => (h x hx).elim

variable {R Q : Rings Y}

def linear (q : R ⟶ Q) :
    SheafOfModules.unit R ⟶ (SheafOfModules.restrictScalars q).obj (SheafOfModules.unit Q) :=
  (SheafOfModules.unitHomEquiv _).symm
    ⟨fun U => (1 : Q.obj.obj U), fun {_ _} i => map_one (Q.obj.map i).hom⟩

lemma linear_apply (q : R ⟶ Q) (V : Opens Y) (a : Scalars R V) :
    (linear q).val.app (op V) a = (q.hom.app (op V) a : Scalars Q V) := by
  exact mul_one (q.hom.app (op V) a)

open Operations

def KernelFamily (q : R ⟶ Q) (y : Y) : Prop :=
  ∃ (V : Opens Y), y ∈ V ∧ ∃ (n : ℕ) (s : Vec R V n),
    (∀ i, reduce q V (s i) = 0) ∧
    ∀ (W : Opens Y) (k : W ≤ V) (a : Scalars R W), reduce q W a = 0 →
      ∀ z : Y, z ∈ W → ∃ (D : Opens Y) (l : D ≤ W), z ∈ D ∧
        ∃ b, familyMap (reg R) s (l.trans k) b = restrict (reg R) l a

/-- Take the kernel once on the target. Local generators lift into it by exactness,
and its relations coincide with those of their images in the structure sheaf. -/
lemma quotient (q : R ⟶ Q) (g : coherent (reg R))
    (liftQ : TopCat.Presheaf.IsLocallySurjective q.hom)
    (gen : ∀ y, KernelFamily q y) :
    ∃ (J : Modules R) (i : J ⟶ reg R), coherent J ∧ ringQuotient J i q := by
  let S := ShortComplex.kernelSequence (linear q)
  let i := kernel.ι (linear q)
  have eq (V : Opens Y) (a : Scalars R V) :
      reduce q V a = 0 ↔ ∃ b, act i V b = a := by
    constructor
    · intro ha
      apply pre S (ShortComplex.kernelSequence_exact _) a
      exact (linear_apply q V a).trans ha
    · rintro ⟨b,rfl⟩
      exact (linear_apply q V _).symm.trans (vanish S b)
  refine ⟨_,i,⟨?_,?_⟩,?_,liftQ,eq⟩
  · intro y
    obtain ⟨V,hy,n,s,hs,hg⟩ := gen y
    choose t ht using fun j => (eq V _).mp (hs j)
    refine ⟨V,hy,n,t,?_⟩
    intro W k a z hz
    obtain ⟨D,l,hd,b,hb⟩ := hg W k (act i W a) ((eq W _).mpr ⟨a,rfl⟩) z hz
    refine ⟨D,l,hd,b,inj i D ?_⟩
    rw [amap,funext ht,nat]
    exact hb
  · intro U n s x hx
    obtain ⟨V,h,hv,m,r,hr⟩ := g.2 U n (fun j => act i U (s j)) x hx
    have rel (W : Opens Y) (k : W ≤ U) a :
        familyMap (reg R) (fun j => act i U (s j)) k a = 0 ↔
          familyMap (kernel (linear q)) s k a = 0 := by
      rw [← amap,← map_zero (act i W), (inj i W).eq_iff]
    exact ⟨V,h,hv,m,fun j => ⟨(r j).val,(rel _ _ _).mp (r j).property⟩,
      fun W k a => hr W k ⟨a.val,(rel _ _ _).mpr a.property⟩⟩
  · intro V
    refine ⟨inj i V,fun a b => (eq V _).mp ?_⟩
    have ha := (eq V (act i V a)).mpr ⟨a,rfl⟩
    exact (map_mul (reduce q V) _ b).trans (by rw [ha,zero_mul])

lemma localData (f : HolomorphicMorphism A B) (hc : IsClosedEmbedding f.map)
    (H : LocalImmersionSections f) (y : Y) :
    KernelFamily f.pull y ∧
    ∀ (W : Opens Y) (t : Scalars (directImage f.map A.ring) W), y ∈ W →
      ∃ (D : Opens Y) (l : D ≤ W), (∃ a, reduce f.pull D a =
        restrict (reg (directImage f.map A.ring)) l t) ∧ y ∈ D := by
  by_cases hy : y ∈ Set.range f.map
  · obtain ⟨x,rfl⟩ := hy
    obtain ⟨U,V,hx,hy,_,n,s,h⟩ := H x
    -- Exclude all points outside this source chart before using its equations.
    let N : Opens Y := ⟨(f.map '' (U : Set X)ᶜ)ᶜ,
      (hc.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
    have hn : f.map x ∈ N := by
      rintro ⟨z,hz,e⟩
      exact hz (hc.injective e ▸ hx)
    let E := V ⊓ N
    have he : f.map x ∈ E := ⟨hy,hn⟩
    have ev : E ≤ V := inf_le_left
    have inside (W : Opens Y) (k : W ≤ E) :
        (Opens.map f.map).obj W = U ⊓ (Opens.map f.map).obj W := by
      refine (inf_eq_right.mpr ?_).symm
      intro z hz
      by_contra hzu
      exact (k (show f.map z ∈ W from hz)).2 ⟨z,hzu,rfl⟩
    constructor
    · refine ⟨E,he,n,fun j => restrict (reg B.ring) ev (s j),?_,?_⟩
      · intro j
        exact (full f E _).symm.trans ((h E ev _ le_rfl (inside E le_rfl)).1 j)
      · intro W k a ha z hz
        obtain ⟨D,l,hd,b,hb⟩ := (h W (k.trans ev) _ le_rfl (inside W k)).2.1
          a ((full f W a).trans ha) z hz
        exact ⟨D,l,hd,b,(shrink (F := reg B.ring) s ev _ b).trans hb⟩
    · intro W t hw
      let M := W ⊓ E
      have mw : M ≤ W := inf_le_left
      have me : M ≤ E := inf_le_right
      let F := reg (directImage f.map A.ring)
      obtain ⟨D,l,hd,a,ha⟩ := (h M (me.trans ev) _ le_rfl (inside M me)).2.2
        (restrict F mw t) _ ⟨hw,he⟩
      have d : (Opens.map f.map).obj D ≤ (Opens.map f.map).obj M :=
        fun _ hz => l hz
      exact ⟨D,l.trans mw,⟨a,(full f D a).symm.trans
        ((ha _ d le_rfl).trans (rr (F := F) mw l t))⟩,hd⟩
  -- Off the image the quotient is zero and the whole ring is the ideal.
  · let N : Opens Y := ⟨(Set.range f.map)ᶜ,hc.isClosed_range.isOpen_compl⟩
    have hn (x : X) : f.map x ∉ N := fun h => h ⟨x,rfl⟩
    constructor
    · obtain ⟨V,hv,n,s,g⟩ := unitGen B.ring y
      have k : V ⊓ N ≤ V := inf_le_left
      refine ⟨V ⊓ N,⟨hv,hy⟩,n,_,?_,fun W j a _ => smaller g k W j a⟩
      exact fun _ => emptyEq f (V ⊓ N) (fun x hx => hn x hx.2) _ _
    · intro W t hw
      exact ⟨W ⊓ N,inf_le_left,⟨0,emptyEq f (W ⊓ N) (fun x hx => hn x hx.2) _ _⟩,hw,hy⟩

end ProperImmersion

theorem properImmersion : Expected.properImmersion.{u} := by
  intro X Y A B f hp hi h
  have hc := ProperImmersion.closed f hp hi
  have d := ProperImmersion.localData f hc h
  refine ⟨hc,ProperImmersion.quotient f.pull (Oka.okaSpace B) ?_ (fun y => (d y).1)⟩
  exact (TopCat.Presheaf.isLocallySurjective_iff _).mpr fun W t y => (d y).2 W t

end FourVolumes.AN05
