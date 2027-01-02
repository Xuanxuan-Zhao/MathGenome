import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWParacompact
import Mathlib.Topology.TietzeExtension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWCylinder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWQuotient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BrownExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ReducedTheory
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Cellular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_2

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.Brown
open Cohomology BrownSpec
set_option maxHeartbeats 800000

variable {A V U P Q : CW.{u}}

def coneMap {i : BasedMap A.val V.val} {k : BasedMap U.val P.val}
    (l : BasedMap A.val U.val) (r : BasedMap V.val P.val)
    (sq : r.comp i = k.comp l) : BasedMap (mappingCone i) (mappingCone k) :=
  Cofiber.glue i ((coneInclusion k).comp r)
    ((coneCylinder k).comp (ContinuousMap.prodMap (ContinuousMap.id I) l.hom))
    (fun a => (coneCylinder_zero k (l a)).trans
      (congrArg (coneInclusion k) (congrArg (fun f => f.hom a) sq.symm)))
    (fun a => coneCylinder_one k (l a))
    (fun t => by
      change coneCylinder k (t,l A.val.point) = _
      rw [l.point_eq, coneCylinder_point])

lemma collapse_natural {i : BasedMap A.val V.val} {k : BasedMap U.val P.val}
    (l : BasedMap A.val U.val) (r : BasedMap V.val P.val)
    (sq : r.comp i = k.comp l) :
    (collapse k).comp (coneMap l r sq) = (suspMap l).comp (collapse i) := by
  apply BasedMap.ext
  refine Cofiber.coneInd i ?_ (fun _ _ => rfl)
  intro x
  exact (suspMap l).point_eq.symm

/-- The two collapses onto the common quotient agree on the smaller cone.
This forces compatibility of their homotopy inverses. -/
lemma glueClasses (E : Theory.{u}) (j : ℤ)
    {i : BasedMap A.val V.val} {k : BasedMap U.val P.val}
    (l : BasedMap A.val U.val) (r : BasedMap V.val P.val)
    (sq : r.comp i = k.comp l)
    (D : ConeModel i Q) (F : ConeModel k Q)
    (comm : F.fromCone.comp (coneMap l r sq) = D.fromCone)
    (s : IsObject (suspension A.val)) (t : IsObject (suspension U.val))
    (a : E.H j U) (b : E.H j V) (compat : E.pull j l a = E.pull j i b) :
    ∃ x : E.H j P, E.pull j k x = a ∧ E.pull j r x = b := by
  let m := coneMap l r sq
  have inv : CofiberSpec.cls F.toCone = CofiberSpec.cls (m.comp D.toCone) := by
    have h₁ := congrArg (CofiberSpec.pull (m.comp D.toCone) (mappingCone k))
      (show CofiberSpec.cls (F.toCone.comp F.fromCone) =
        CofiberSpec.cls (.id _) from Quotient.sound F.right)
    have h₃ : CofiberSpec.cls (F.toCone.comp (D.fromCone.comp D.toCone)) =
        CofiberSpec.cls F.toCone := by
      obtain ⟨H⟩ := D.left
      apply Quotient.sound
      exact ⟨H.compContinuousMap F.toCone.hom⟩
    change CofiberSpec.cls (F.toCone.comp ((F.fromCone.comp m).comp D.toCone)) =
      CofiberSpec.cls (m.comp D.toCone) at h₁
    change F.fromCone.comp m = D.fromCone at comm
    rw [comm] at h₁
    exact h₃.symm.trans h₁
  have nat : boundary E.toGradedFunctor j F t a =
      boundary E.toGradedFunctor j D s (E.pull j l a) := by
    change E.pull (j+1) (X := Q) (Y := Susp U t) ((collapse k).comp F.toCone)
      (E.shift j U t a) = E.pull (j+1) (X := Q) (Y := Susp A s)
      ((collapse i).comp D.toCone) (E.shift j A s (E.pull j l a))
    rw [E.natural j l s t a, ← AddMonoidHom.comp_apply, ← E.composition]
    apply DFunLike.congr_fun
    apply E.homotopy
    apply Cofiber.hom
    rw [show (suspMap l).comp ((collapse i).comp D.toCone) =
        ((collapse k).comp m).comp D.toCone by rw [show (collapse k).comp m =
          (suspMap l).comp (collapse i) from collapse_natural l r sq]; rfl]
    obtain ⟨H⟩ := Cofiber.hom inv
    apply Quotient.sound
    exact ⟨H.compContinuousMap (collapse k).hom⟩
  obtain ⟨x,hx⟩ := ((E.cofiber j k F t).2.1 a).mp
    (nat.trans (by rw [compat]; exact ((E.cofiber j i D s).2.1 _).mpr ⟨b,rfl⟩))
  have hz : E.pull j i (b - E.pull j r x) = 0 := by
    rw [map_sub, sub_eq_zero, ← compat, ← hx, ← AddMonoidHom.comp_apply,
      ← E.composition, ← AddMonoidHom.comp_apply, ← E.composition, sq]
  obtain ⟨y,hy⟩ := ((E.cofiber j i D s).1 _).mp hz
  refine ⟨x + E.pull j (X := P) (Y := Q) (F.fromCone.comp (coneInclusion k)) y, ?_, ?_⟩
  · rw [map_add, hx, ((E.cofiber j k F t).1 _).mpr ⟨y,rfl⟩, add_zero]
  · rw [map_add, ← AddMonoidHom.comp_apply, ← E.composition]
    have e : (F.fromCone.comp (coneInclusion k)).comp r =
        D.fromCone.comp (coneInclusion i) := by rw [← comm]; rfl
    rw [e, hy, add_sub_cancel]

open P202.Cellular JointTopology.Homotopy Topology

lemma collapsePresents {X : Type u} [TopologicalSpace X] (B : Set X) :
    HCWQuotient.Presents B (Quot.mk (collapseRel (· ∈ B))) := by
  refine ⟨isQuotientMap_quot_mk, fun x y => ⟨fun h => ?_, ?_⟩⟩
  · let p : Quot (collapseRel (· ∈ B)) → HCWQuotient.Collapse B :=
      Quot.lift (HCWQuotient.proj B) (fun _ _ e => Quotient.sound (Or.inr e))
    exact (HCWQuotient.presents B).2 x y |>.mp (congrArg p h)
  · rintro (rfl|h)
    · rfl
    · exact Quot.sound h

lemma quotientCW {X : Type u} [TopologicalSpace X] [CWStructure X]
    (B : Subcomplex X) (b : B) (Y : BasedSpace.{u}) (p : X → Y)
    (hp : HCWQuotient.Presents B.carrier p) (hb : p b.val = Y.point) :
    IsObject Y := by
  obtain ⟨c,e,h,_⟩ := HCWQuotient.quotient B b p hp
  let := c
  refine ⟨⟨C1_6.cwGenerated Y, weakHausdorff_of_t2⟩, ⟨c, e 0 (.inl ⟨rfl⟩), ?_⟩⟩
  exact ⟨⟨0, by simp⟩, (h _).trans hb⟩

lemma suspensionCW (X : CW.{u}) : IsObject (suspension X.val) := by
  obtain ⟨c⟩ := X.property.2
  let := c.val
  obtain ⟨d,B,b,_,h,hb,_⟩ := HCWQuotient.suspend X.val.point (Cellular.point_mem_zero X.val c)
  let := d
  apply quotientCW B b _ (fun p => suspMk X.val p.1 p.2)
  · rw [h]
    exact collapsePresents _
  · rw [hb]
    exact Cofiber.susOne _ _

lemma attachZero (E : Theory.{u}) (j : ℤ) (i : BasedMap A.val V.val)
    (D : ConeModel i Q) (b : E.H j V) (hb : E.pull j i b = 0) :
    ∃ y : E.H j Q, E.pull j (X := V) (Y := Q) (D.fromCone.comp (coneInclusion i)) y = b :=
  ((E.cofiber j i D (suspensionCW A)).1 b).mp hb

abbrev part (V : CW.{u}) (c : Spaces.basedCells V.val) (B : Spaces.pairs V.val c) :=
  letI := c.val
  based ↥B.val.carrier ⟨V.val.point,B.property⟩

def inc (V : CW.{u}) (c : Spaces.basedCells V.val) (B : Spaces.pairs V.val c) :
    BasedMap (part V c B) V.val :=
  ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl⟩

lemma coneOfQuotient (V : CW.{u}) (c : Spaces.basedCells V.val) (B : Spaces.pairs V.val c)
    (o : IsObject (part V c B)) (p : BasedMap V.val Q.val)
    (hp : letI := c.val; HCWQuotient.Presents B.val.carrier p.hom) :
    ∃ D : ConeModel (A := ⟨_,o⟩) (X := V) (inc V c B) Q,
      D.fromCone.comp (coneInclusion (inc V c B)) = p ∧
      ∀ t a, D.fromCone (coneCylinder (inc V c B) (t,a)) = Q.val.point := by
  let := c.val
  let i := inc V c B
  let Y := based (Quot (collapseRel (· ∈ B.val.carrier))) (Quot.mk _ V.val.point)
  let q : BasedMap V.val Y := ⟨⟨Quot.mk _,continuous_quot_mk⟩,rfl⟩
  have hq : HCWQuotient.Presents B.val.carrier q.hom := collapsePresents _
  have e : Function.FactorsThrough p.hom q.hom :=
    fun {x y} h => (hp.2 x y).mpr ((hq.2 x y).mp h)
  have d : Function.FactorsThrough q.hom p.hom :=
    fun {x y} h => (hq.2 x y).mpr ((hp.2 x y).mp h)
  have he (x) : hq.1.lift p.hom e (q x) = p x :=
    DFunLike.congr_fun (hq.1.lift_comp p.hom e) x
  have hd (x) : hp.1.lift q.hom d (p x) = q x :=
    DFunLike.congr_fun (hp.1.lift_comp q.hom d) x
  let f : BasedMap Y Q.val := ⟨hq.1.lift p.hom e, (he _).trans p.point_eq⟩
  let g : BasedMap Q.val Y := ⟨hp.1.lift q.hom d, by rw [← p.point_eq]; exact hd _⟩
  have gf : g.comp f = .id Y := by
    apply BasedMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hq.1.surjective y
    exact (congrArg g (he x)).trans (hd x)
  have fg : f.comp g = .id Q.val := by
    apply BasedMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hp.1.surjective y
    exact (congrArg f (hd x)).trans (he x)
  obtain ⟨a,b,ha,hc,ba,ab⟩ := Cofiber.inclusion V.val c B
  have left : ((b.comp g).comp (f.comp a)).hom.HomotopicRel
      (BasedMap.id (mappingCone i)).hom {(mappingCone i).point} := by
    change (b.comp ((g.comp f).comp a)).hom.HomotopicRel _ _
    rw [gf]
    exact ba
  have right : ((f.comp a).comp (b.comp g)).hom.HomotopicRel
      (BasedMap.id Q.val).hom {Q.val.point} := by
    rw [← fg]
    apply Cofiber.hom
    exact congrArg (CofiberSpec.pull g Q.val)
      (show CofiberSpec.cls (f.comp (a.comp b)) = CofiberSpec.cls f from
        Quotient.sound (ab.comp_continuousMap f.hom))
  refine ⟨⟨b.comp g,f.comp a,right,left⟩, BasedMap.ext fun x => ?_, fun t z => ?_⟩
  · exact (congrArg f (ha x)).trans (he x)
  · exact (congrArg f (hc t z)).trans f.point_eq

/-- A pushout along a subcomplex. Outside the identified part the right
map is one-to-one, and the two pieces give the final topology. -/
lemma pushoutGlue (E : Theory.{u}) (j : ℤ)
    (V P : CW.{u}) (c : Spaces.basedCells V.val) (d : Spaces.basedCells P.val)
    (B : Spaces.pairs V.val c) (C : Spaces.pairs P.val d)
    (o : IsObject (part V c B)) (w : IsObject (part P d C))
    (l : BasedMap (part V c B) (part P d C)) (r : BasedMap V.val P.val)
    (sq : r.comp (inc V c B) = (inc P d C).comp l)
    (pre : letI := c.val; letI := d.val; ∀ x, r x ∈ C.val.carrier ↔ x ∈ B.val.carrier)
    (inj : letI := c.val; Set.InjOn r.hom B.val.carrierᶜ)
    (finalMap : IsQuotientMap (Sum.elim (inc P d C).hom r.hom))
    (a : E.H j ⟨_,w⟩) (b : E.H j V)
    (compat : E.pull j (X := ⟨_,o⟩) (Y := ⟨_,w⟩) l a =
      E.pull j (X := ⟨_,o⟩) (Y := V) (inc V c B) b) :
    ∃ x : E.H j P, E.pull j (X := ⟨_,w⟩) (Y := P) (inc P d C) x = a ∧
      E.pull j r x = b := by
  let := c.val
  let := d.val
  let Y := based (Quot (collapseRel (· ∈ C.val.carrier))) (Quot.mk _ P.val.point)
  let p : BasedMap P.val Y := ⟨⟨Quot.mk _,continuous_quot_mk⟩,rfl⟩
  have hp : HCWQuotient.Presents C.val.carrier p.hom := collapsePresents _
  let Q' : CW := ⟨Y,quotientCW C.val ⟨_,C.property⟩ Y p.hom hp rfl⟩
  have const (x : part P d C) : p (inc P d C x) = p (r V.val.point) := by
    rw [show r V.val.point = P.val.point from r.point_eq]
    exact Quot.sound ⟨x.property,C.property⟩
  have hpr : HCWQuotient.Presents B.val.carrier (p.comp r).hom := by
    constructor
    · have ht := hp.1.comp finalMap
      let g : part P d C ⊕ V.val → V.val := Sum.elim (fun _ => V.val.point) id
      have eq : p.hom ∘ Sum.elim (inc P d C).hom r.hom = (p.comp r).hom ∘ g := by
        funext z
        cases z with
        | inl x => exact const x
        | inr x => rfl
      rw [eq] at ht
      exact IsQuotientMap.of_comp (continuous_const.sumElim continuous_id) (p.comp r).hom.continuous ht
    · intro x y
      change p.hom (r x) = p.hom (r y) ↔ _
      rw [hp.2, pre, pre]
      refine ⟨?_,fun h => h.imp (congrArg r.hom) id⟩
      rintro (h|h)
      · by_cases hx : x ∈ B.val.carrier
        · exact Or.inr ⟨hx,(pre y).mp (h ▸ (pre x).mpr hx)⟩
        · exact Or.inl (inj hx (fun hy => hx ((pre x).mp (h.symm ▸ (pre y).mpr hy))) h)
      · exact Or.inr h
  obtain ⟨D,hD,hc⟩ := coneOfQuotient (Q := Q') V c B o (p.comp r) hpr
  obtain ⟨F,hF,hf⟩ := coneOfQuotient (Q := Q') P d C w p hp
  refine glueClasses E j l r sq D F ?_ (suspensionCW _) (suspensionCW _) a b compat
  apply BasedMap.ext
  refine Cofiber.coneInd (inc V c B) ?_ ?_
  · intro x
    exact (congrArg (fun f => f.hom (r x)) hF).trans
      (congrArg (fun f => f.hom x) hD.symm)
  · intro t z
    exact (hf t (l z)).trans (hc t z).symm

open Set
section Coproduct
variable {J : Type u} (X : J → Type u) [∀ i, TopologicalSpace (X i)]
  [∀ i, CWStructure (X i)]

local instance disjointCells : CellStructure (Σ i, X i) where
  Cell n := Σ i, Cell (X i) n
  characteristic n a :=
    ⟨fun z => ⟨a.1, characteristic (X a.1) n a.2 z⟩,
      continuous_sigmaMk.comp (characteristic (X a.1) n a.2).continuous⟩

lemma sigmaOpen (i : J) (n : ℕ) (a : Cell (X i) n) :
    @openCell (Σ i, X i) _ (disjointCells X) n ⟨i,a⟩ = Sigma.mk i '' openCell (X i) n a :=
  range_comp (Sigma.mk i) (interiorMap (X i) n a)

@[instance_reducible] def disjointCW : CWStructure (Σ i, X i) := by
  classical
  letI : ∀ i, T2Space (X i) := fun _ => CWStructure.hausdorff
  refine P202.Topology.cwStructureOfWeak ?_ ?_ ?_ ?_ ?_ ?_
  · rintro n ⟨i,a⟩
    exact IsEmbedding.sigmaMk.comp (CWStructure.interior_embedding n a)
  · rintro ⟨n,i,a⟩ _ ⟨m,k,b⟩ _ h
    change Disjoint (openCell (Σ i, X i) n ⟨i,a⟩) (openCell (Σ i, X i) m ⟨k,b⟩)
    rw [sigmaOpen, sigmaOpen]
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    cases e
    have he : (⟨n,a⟩ : Σ n, Cell (X i) n) = ⟨m,b⟩ :=
      P202.Topology.CellularApproximation.cellIndex_unique hx hy
    cases he
    exact h rfl
  · apply eq_univ_of_forall
    rintro ⟨i,x⟩
    have hx : x ∈ ⋃ n, ⋃ a : Cell (X i) n, openCell (X i) n a := by
      rw [CWStructure.cover]; trivial
    obtain ⟨n,a,h⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨n,⟨i,a⟩, by rw [sigmaOpen]; exact mem_image_of_mem _ h⟩
  · rintro n ⟨i,a⟩ x _
    obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp (CWStructure.boundary_lands n a (mem_univ x))
    obtain ⟨b,hb⟩ := mem_iUnion.mp h
    exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr ⟨⟨i,b⟩,by
      rw [sigmaOpen]; exact mem_image_of_mem _ hb⟩⟩
  · rintro n ⟨i,a⟩
    obtain ⟨F,hF⟩ := CWStructure.closure_finite n a
    let j : (Σ m, Cell (X i) m) → (Σ m, Cell (Σ i, X i) m) := fun b => ⟨b.1,i,b.2⟩
    refine ⟨F.image j, ?_⟩
    rintro _ ⟨z,rfl⟩
    obtain ⟨b,hb,h⟩ := mem_iUnion₂.mp (hF ⟨z,rfl⟩)
    refine mem_iUnion₂.mpr ⟨j b,Finset.mem_image_of_mem j hb, ?_⟩
    exact (sigmaOpen X i b.1 b.2).symm ▸ mem_image_of_mem (Sigma.mk i) h
  · intro S
    exact ⟨fun h n a => h.preimage (characteristic _ n a).continuous,
      fun h => isClosed_sigma_iff.mpr fun i =>
        (CWStructure.weak_topology _).mpr fun n a => h n ⟨i,a⟩⟩
end Coproduct

lemma vertexSubcomplex {X : Type u} [TopologicalSpace X] [CWStructure X] (S : Set X)
    (h : ∀ x ∈ S, ∃ c : Cell X 0, x ∈ openCell X 0 c) :
    ∃ A : Subcomplex X, A.carrier = S := by
  let C := fun n => {c : Cell X n | n = 0 ∧ openCell X n c ⊆ S}
  have eq : (⋃ n, ⋃ c : C n, openCell X n c.val) = S := by
    apply Subset.antisymm (iUnion_subset fun n => iUnion_subset fun c => c.property.2)
    intro x hx
    obtain ⟨c,hc⟩ := h x hx
    refine mem_iUnion₂.mpr ⟨0,⟨c,rfl,?_⟩,hc⟩
    obtain ⟨z,rfl⟩ := hc
    rintro _ ⟨w,rfl⟩
    rwa [Subsingleton.elim w z]
  refine ⟨⟨C,?_⟩,eq⟩
  rintro n c ⟨rfl,hc⟩
  rw [eq]
  have hs : IsClosed (openCell X 0 c) := by
    let : T2Space X := CWStructure.hausdorff
    apply Set.Subsingleton.isClosed
    rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩
    rw [Subsingleton.elim w z]
  rwa [hs.closure_eq]

lemma wedgeCells {J : Type u} [Nonempty J] (X : J → CW.{u})
    (c : ∀ i, Spaces.basedCells (X i).val) :
    let Y := fun i => (X i).val
    IsObject (wedgeSpace Y) ∧
      ∃ d : Spaces.basedCells (wedgeSpace Y), ∀ i,
        letI := (c i).val
        letI := d.val
        JointTopology.HCWGlueSpec.SubcomplexMap (wedgeInclusion Y i).hom := by
  classical
  let Y := fun i => (X i).val
  let Z := fun i => ↥(Y i)
  let : ∀ i, CWStructure (Z i) := fun i => (c i).val
  let := disjointCW Z
  let S : Set (Σ i, Z i) := {z | z.2 = (Y z.1).point}
  have hs : ∀ z ∈ S, ∃ a : Cell (Σ i, Z i) 0, z ∈ openCell (Σ i, Z i) 0 a := by
    rintro ⟨i,x⟩ (h : x = (Y i).point)
    obtain ⟨a,ha⟩ := (c i).property
    refine ⟨⟨i,a⟩, ?_⟩
    rw [h, sigmaOpen]
    exact mem_image_of_mem _ ha
  obtain ⟨B,hB⟩ := vertexSubcomplex S hs
  let j : J := Classical.arbitrary J
  let b : Σ i, Z i := ⟨j,(Y j).point⟩
  let p : (Σ i, Z i) → wedgeSpace Y := fun z => Quot.mk (wedgeRel Y) (.inr z)
  have pt (z) (hz : z ∈ S) : p z = (wedgeSpace Y).point := by
    obtain ⟨i,x⟩ := z
    change x = (Y i).point at hz
    exact Quot.sound ⟨i, by rw [hz], rfl⟩
  let b' : B := ⟨b, hB.symm ▸ (show b ∈ S from rfl)⟩
  have hp : HCWQuotient.Presents B.carrier p := by
    rw [hB]
    constructor
    · let g : PUnit ⊕ (Σ i, Z i) → Σ i, Z i := Sum.elim (fun _ => b) id
      have e : p ∘ g = Quot.mk (wedgeRel Y) := by
        funext z
        cases z with
        | inl x => exact pt b rfl
        | inr x => rfl
      exact IsQuotientMap.of_comp (f := g) (continuous_const.sumElim continuous_id)
        (continuous_quot_mk.comp continuous_inr) (e.symm ▸ isQuotientMap_quot_mk)
    · intro x y
      constructor
      · intro h
        let q := HCWQuotient.proj S
        let f : wedgeSpace Y → HCWQuotient.Collapse S :=
          Quot.lift (Sum.elim (fun _ => q b) q) (by
            rintro _ _ ⟨i,rfl,rfl⟩
            exact Quotient.sound (Or.inr ⟨rfl,rfl⟩))
        exact ((HCWQuotient.presents S).2 x y).mp (congrArg f h)
      · rintro (rfl|h)
        · rfl
        · exact (pt x h.1).trans (pt y h.2).symm
  
  refine ⟨quotientCW B b' _ p hp (pt b rfl),?_⟩
  obtain ⟨d,e,hv,he⟩ := HCWQuotient.quotient B b' p hp
  refine ⟨⟨d,e 0 (.inl ⟨rfl⟩),⟨0,by simp⟩,(hv _).trans (pt b rfl)⟩,fun i => ?_⟩
  have hi : HCWCylinder.EndMap (Sigma.mk i : Z i → Σ i, Z i) :=
    HCWCylinder.endOf IsClosedEmbedding.sigmaMk (fun n a => ⟨⟨i,a⟩,fun _ => rfl⟩)
  obtain ⟨_,hi'⟩ := HCWCylinder.descendEnd b' hp e hv he hi
    (Cellular.point_mem_zero _ (c i)) (fun x hx => by rw [hB] at hx; exact hx)
  exact hi'

lemma wedgeCW {J : Type u} [Nonempty J] (X : J → CW.{u}) :
    IsObject (wedgeSpace fun i => (X i).val) :=
  (wedgeCells X fun i => (X i).property.2.some).1

abbrev wedgeObj {J : Type u} [Nonempty J] (X : J → CW.{u}) : CW.{u} :=
  ⟨_,wedgeCW X⟩

abbrev summand {J : Type u} [Nonempty J] (X : J → CW.{u}) (i : J) :
    BasedMap (X i).val (wedgeObj X).val :=
  wedgeInclusion (fun k => (X k).val) i

lemma prescribe (E : Theory.{u}) (j : ℤ) {J : Type u} [Nonempty J] (X : J → CW.{u})
    (a : ∀ i, E.H j (X i)) :
    ∃ b : E.H j (wedgeObj X), ∀ i, E.pull j (summand X i) b = a i := by
  obtain ⟨b,h⟩ := (E.wedge j X (wedgeCW X)).2 a
  exact ⟨b, congrFun h⟩

def assemble {J : Type u} [Nonempty J] (X : J → CW.{u})
    (f : ∀ i, BasedMap (X i).val V.val) : BasedMap (wedgeObj X).val V.val := by
  let p : PUnit ⊕ (Σ i, (X i).val) → V.val :=
    Sum.elim (fun _ => V.val.point) (fun z => f z.1 z.2)
  have h : ∀ x y, wedgeRel (fun i => (X i).val) x y → p x = p y := by
    rintro _ _ ⟨i,rfl,rfl⟩
    exact (f i).point_eq
  exact ⟨⟨Quot.lift p h,continuous_quot_lift h (continuous_const.sumElim
    (continuous_sigma_iff.mpr fun i => (f i).hom.continuous))⟩,rfl⟩

lemma attachFamily (E : Theory.{u}) (j : ℤ) {J : Type u} [Nonempty J]
    (X : J → CW.{u}) (f : ∀ i, BasedMap (X i).val V.val)
    (D : ConeModel (assemble X f) Q) (b : E.H j V) (hb : ∀ i, E.pull j (f i) b = 0) :
    ∃ y : E.H j Q, E.pull j (X := V) (Y := Q)
      (D.fromCone.comp (coneInclusion (assemble X f))) y = b := by
  apply attachZero E j _ D
  apply (E.wedge j X (wedgeCW X)).1
  rw [map_zero]
  funext i
  change E.pull j (summand X i) (E.pull j (assemble X f) b) = 0
  rw [← AddMonoidHom.comp_apply, ← E.composition]
  exact hb i

lemma killed {J : Type u} [Nonempty J] (X : J → CW.{u})
    (f : ∀ i, BasedMap (X i).val V.val) (D : ConeModel (assemble X f) Q) (i : J) :
    let k := D.fromCone.comp (coneInclusion (assemble X f))
    CofiberSpec.cls (k.comp (f i)) = CofiberSpec.cls (.const _ _) := by
  let g := assemble X f
  let s := summand X i
  apply Cofiber.rel (D.fromCone.hom.comp ((coneCylinder g).comp
    (ContinuousMap.prodMap (ContinuousMap.id I) s.hom)))
  · intro x
    exact congrArg D.fromCone (coneCylinder_zero g (s x))
  · intro x
    exact (congrArg D.fromCone (coneCylinder_one g (s x))).trans D.fromCone.point_eq
  · intro t
    change D.fromCone (coneCylinder g (t,s (X i).val.point)) = _
    rw [s.point_eq,coneCylinder_point,D.fromCone.point_eq]

/-- All positive degrees may be supplied at once. -/
lemma addGenerators (E : Theory.{u}) (j : ℤ) (Z : CW.{u}) (z : E.H j Z)
    (S : ℕ → CW.{u}) :
    ∃ (K : CW.{u}) (f : BasedMap Z.val K.val) (a : E.H j K),
      E.pull j f a = z ∧ ∀ n, Function.Surjective (evaluate E j (S n) K a) := by
  let J := Option (Σ n, E.H j (S n))
  let X : J → CW.{u} := fun i => i.elim Z (fun t => S t.1)
  let v : ∀ i, E.H j (X i) := fun i => by
    cases i with
    | none => exact z
    | some t => exact t.2
  obtain ⟨a,h⟩ := prescribe E j X v
  refine ⟨wedgeObj X,summand X none,a,h none,fun n b => ?_⟩
  exact ⟨CofiberSpec.cls (summand X (some ⟨n,b⟩)),h (some ⟨n,b⟩)⟩

open P202Specs.Topology
namespace Cubes
open private vertices from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2

lemma cwCube (n : ℕ) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CWStructure X) (A : Subcomplex X)
      (e : X ≃ₜ UnitCube n), ∀ x, x ∈ A.carrier ↔ e x ∈ CubeBoundary n := by
  induction n with
  | zero =>
    let X := ULift.{u} Unit
    obtain ⟨c,_⟩ := vertices X
    let e : X ≃ₜ UnitCube 0 :=
      { toFun := fun _ => default
        invFun := fun _ => default
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
    refine ⟨X, inferInstance, c, P202.Topology.emptySubcomplex X, e, fun x => ?_⟩
    simp [CubeBoundary, Cube.boundary]
  | succ n ih =>
    obtain ⟨X,t,c,A,e,h⟩ := ih
    obtain ⟨d,_,parts⟩ := HCells.prism X
    obtain ⟨B,hB⟩ := parts A {0,1} (Subset.rfl)
    let g : I × X ≃ₜ UnitCube (n+1) :=
      { toFun := fun p => Fin.cons p.1 (e p.2)
        invFun := fun z => (z 0, e.symm (fun i => z i.succ))
        left_inv := by intro p; simp
        right_inv := by
          intro z
          funext i
          cases i using Fin.cases <;> simp
        continuous_toFun := Continuous.finCons (A := fun _ : Fin (n+1) => I) continuous_fst (e.continuous.comp continuous_snd)
        continuous_invFun := (continuous_apply _).prodMk (e.symm.continuous.comp
          (continuous_pi fun i => continuous_apply _)) }
    refine ⟨_,_,d,B,g,fun p => ?_⟩
    rw [hB]
    change p.1 ∈ ({0,1} : Set I) ∨ p.2 ∈ A.carrier ↔ _
    rw [h]
    simp [CubeBoundary, Cube.boundary, g, Fin.exists_fin_succ]
end Cubes

lemma sphereCW (n : ℕ) : IsObject (BrownSpec.sphere.{u} (n+1)) := by
  obtain ⟨X,t,c,A,e,h⟩ := Cubes.cwCube.{u} (n+1)
  obtain ⟨q,hq,hb,hf,_⟩ := sphereComparison.{u} n
  let Y := BrownSpec.sphere.{u} (n+1)
  let p : X → Y := fun x => ULift.up (q (e x))
  have pt (x) : p x = Y.point ↔ x ∈ A.carrier := by
    rw [h, ← hb]
    exact ULift.up_inj
  let a := e.symm (fun _ => 0)
  have ha : a ∈ A.carrier := by
    rw [h, show e a = _ from e.apply_symm_apply _]
    exact ⟨0,Or.inl rfl⟩
  refine quotientCW A ⟨a,ha⟩ Y p ⟨Homeomorph.ulift.symm.isQuotientMap.comp
    (hq.comp e.isQuotientMap), ?_⟩ ((pt a).mpr ha)
  intro x y
  constructor
  · intro hx
    rcases hf (e x) (e y) (congrArg ULift.down hx) with he|he
    · exact Or.inl (e.injective he)
    · have h₀ : p x = Y.point := congrArg ULift.up he
      exact Or.inr ⟨(pt x).mp h₀,(pt y).mp (hx.symm.trans h₀)⟩
  · rintro (rfl|⟨hx,hy⟩)
    · rfl
    · exact ((pt x).mpr hx).trans ((pt y).mpr hy).symm

abbrev S (n : ℕ) : CW.{u} := ⟨_,sphereCW n⟩

lemma sphereClasses (n : ℕ) (Y : BasedSpace.{u}) :
    Nonempty (Spaces.Classes (S.{u} n).val Y ≃ Spaces.pi (n+1) Y) := by
  obtain ⟨_,_,_,_,h⟩ := sphereComparison.{u} n
  obtain ⟨F,_,surj,ker⟩ := h Y
  let T := Spaces.sphere (n+1)
  let down : BasedMap (S n).val Y → PointedMap T Y T.point Y.point :=
    fun f => ⟨f.hom.comp ⟨ULift.up,continuous_uliftUp⟩,f.point_eq⟩
  let up : PointedMap T Y T.point Y.point → BasedMap (S n).val Y :=
    fun f => ⟨f.map.comp ⟨ULift.down,continuous_uliftDown⟩,f.point⟩
  have eq (f g : BasedMap (S n).val Y) : F (down f) = F (down g) ↔
      f.hom.HomotopicRel g.hom {(S n).val.point} := by
    rw [ker]
    constructor
    · rintro ⟨H⟩
      refine ⟨⟨H.toHomotopy.compContinuousMap ⟨ULift.down,continuous_uliftDown⟩,?_⟩⟩
      rintro t _ (rfl : _ = (S n).val.point)
      exact H.eq_fst t (mem_singleton T.point)
    · rintro ⟨H⟩
      refine ⟨⟨H.toHomotopy.compContinuousMap ⟨ULift.up,continuous_uliftUp⟩,?_⟩⟩
      rintro t _ (rfl : _ = T.point)
      exact H.eq_fst t (mem_singleton (S n).val.point)
  let k : Spaces.Classes (S n).val Y → Spaces.pi (n+1) Y :=
    Quotient.lift (fun f => F (down f)) (fun f g => (eq f g).mpr)
  refine ⟨Equiv.ofBijective k ⟨?_,?_⟩⟩
  · intro x y
    induction x using Quotient.ind with
    | _ f =>
      induction y using Quotient.ind with
      | _ g => exact fun h => Quotient.sound ((eq f g).mp h)
  · intro y
    obtain ⟨f,rfl⟩ := surj y
    exact ⟨CofiberSpec.cls (up f),rfl⟩

lemma compactStage {Y : Type u} [TopologicalSpace Y] [CWStructure Y]
    (R : ℕ → Set Y) (mono : Monotone R)
    (exhaust : ∀ n (c : Cell Y n), ∃ m, openCell Y n c ⊆ R m)
    (B : Set Y) (hB : IsCompact B) : ∃ m, B ⊆ R m := by
  obtain ⟨A,fin,h⟩ := Cellular.compactSubset B hB
  choose f hf using exhaust
  obtain ⟨m,hm⟩ := (fin.image (fun c : Σ n, Cell Y n => f c.1 c.2)).bddAbove
  refine ⟨m,h.trans ?_⟩
  intro y hy
  obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp hy
  exact mono (hm ⟨⟨n,c.val⟩, c.property,rfl⟩) (hf n c.val hc)

lemma factorBased {Y Z W : BasedSpace.{u}} (i : BasedMap Z Y) (hi : IsEmbedding i.hom)
    (f : BasedMap W Y) (h : range f.hom ⊆ range i.hom) :
    ∃ g : BasedMap W Z, i.comp g = f := by
  choose g hg using (fun x => h (mem_range_self (f := f.hom) x))
  have e : i.hom ∘ g = f.hom := funext hg
  have cg : Continuous g := hi.continuous_iff.mpr (e.symm ▸ f.hom.continuous)
  exact ⟨⟨⟨g,cg⟩,hi.injective ((hg W.point).trans (f.point_eq.trans i.point_eq.symm))⟩,
    BasedMap.ext hg⟩

/-- Repeatedly coequalizing all pairs with equal pullback suffices.
There is no need for an injectivity statement about the stage inclusions. -/
lemma universalUnion (E : Theory.{u}) (j : ℤ) (K : CW.{u}) (a : E.H j K)
    (X : ℕ → CW.{u}) (v : ∀ m, E.H j (X m)) (i : ∀ m, BasedMap (X m).val K.val)
    (hi : ∀ m, IsEmbedding (i m).hom) (mono : Monotone fun m => range (i m).hom)
    (c : Spaces.basedCells K.val)
    (exhaust : letI := c.val; ∀ n (b : Cell K.val n), ∃ m, openCell K.val n b ⊆ range (i m).hom)
    (compat : ∀ m, E.pull j (i m) a = v m)
    (surj : ∀ n, Function.Surjective (evaluate E j (S n) (X 0) (v 0)))
    (next : ∀ m, ∃ t : BasedMap (X m).val (X (m+1)).val,
      (i (m+1)).comp t = i m ∧ ∀ n (f g : BasedMap (S n).val (X m).val),
      E.pull j f (v m) = E.pull j g (v m) →
        CofiberSpec.cls (t.comp f) = CofiberSpec.cls (t.comp g)) :
    universal E j K a := by
  let := c.val
  intro n
  refine ⟨sphereCW n,?_,?_⟩
  · intro x y
    obtain ⟨f,rfl⟩ := Quotient.exists_rep x
    obtain ⟨g,rfl⟩ := Quotient.exists_rep y
    let : CompactSpace (S.{u} n).val :=
      inferInstanceAs (CompactSpace (ULift.{u} (P202.Cellular.Sphere (n+1+1))))
    obtain ⟨m,hm⟩ := compactStage _ mono exhaust _
      ((isCompact_range f.hom.continuous).union (isCompact_range g.hom.continuous))
    obtain ⟨f',rfl⟩ := factorBased (i m) (hi m) f (Subset.trans subset_union_left hm)
    obtain ⟨g',rfl⟩ := factorBased (i m) (hi m) g (Subset.trans subset_union_right hm)
    intro h
    change E.pull j (X := S n) (Y := K) ((i m).comp f') a =
      E.pull j (X := S n) (Y := K) ((i m).comp g') a at h
    rw [E.composition, E.composition, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply,compat] at h
    obtain ⟨t,ht,hkill⟩ := next m
    rw [← ht]
    obtain ⟨H⟩ := Cofiber.hom (hkill n f' g' h)
    exact Quotient.sound ⟨H.compContinuousMap (i (m+1)).hom⟩
  · intro b
    obtain ⟨x,hx⟩ := surj n b
    obtain ⟨f,rfl⟩ := Quotient.exists_rep x
    refine ⟨CofiberSpec.cls ((i 0).comp f),?_⟩
    change E.pull j (X := S n) (Y := K) ((i 0).comp f) a = b
    rw [E.composition,AddMonoidHom.comp_apply,compat]
    exact hx

abbrev ends (X : CW.{u}) := wedgeObj (fun _ : ULift.{u} Bool => X)

abbrev face (X : CW.{u}) (b : Bool) : BasedMap X.val (ends X).val :=
  summand (fun _ : ULift.{u} Bool => X) (ULift.up b)

/-- Data for gluing the two ends of a reduced cylinder to U. Q models
both the cylinder with its ends collapsed and the pushout modulo U. -/
structure CylinderSquare {X U : CW.{u}} (f g : BasedMap X.val U.val)
    (P : CW.{u}) (k : BasedMap U.val P.val) where
  V : CW.{u}
  i : BasedMap (ends X).val V.val
  proj : BasedMap V.val X.val
  left : proj.comp (i.comp (face X false)) = .id _
  right : proj.comp (i.comp (face X true)) = .id _
  hom : CofiberSpec.cls (i.comp (face X false)) = CofiberSpec.cls (i.comp (face X true))
  l : BasedMap (ends X).val U.val
  start : CofiberSpec.cls (l.comp (face X false)) = CofiberSpec.cls f
  finish : CofiberSpec.cls (l.comp (face X true)) = CofiberSpec.cls g
  r : BasedMap V.val P.val
  sq : r.comp i = k.comp l
  Q : CW.{u}
  D : ConeModel i Q
  F : ConeModel k Q
  comm : F.fromCone.comp (coneMap l r sq) = D.fromCone

variable {X : CW.{u}} {f g : BasedMap X.val U.val} {k : BasedMap U.val P.val}

lemma post {W Y Z : BasedSpace.{u}} (r : BasedMap Y Z) {p q : BasedMap W Y}
    (h : CofiberSpec.cls p = CofiberSpec.cls q) :
    CofiberSpec.cls (r.comp p) = CofiberSpec.cls (r.comp q) :=
  Quotient.sound ((Cofiber.hom h).comp_continuousMap r.hom)

lemma CylinderSquare.equalizes (d : CylinderSquare f g P k) :
    CofiberSpec.cls (k.comp f) = CofiberSpec.cls (k.comp g) := by
  refine (post k d.start.symm).trans
    (Eq.trans ?_ (post k d.finish))
  have h : ∀ b, k.comp (d.l.comp (face X b)) = d.r.comp (d.i.comp (face X b)) :=
    fun b => congrArg (fun t => t.comp (face X b)) d.sq.symm
  rw [h,h]
  exact post _ d.hom

lemma CylinderSquare.extend (d : CylinderSquare f g P k) (E : Theory.{u}) (j : ℤ)
    (a : E.H j U) (h : E.pull j f a = E.pull j g a) :
    ∃ y : E.H j P, E.pull j k y = a := by
  let b := E.pull j d.proj (E.pull j f a)
  have compat : E.pull j d.l a = E.pull j d.i b := by
    apply (E.wedge j (fun _ : ULift.{u} Bool => X) (wedgeCW _)).1
    funext z
    change E.pull j (face X z.down) (E.pull j d.l a) =
      E.pull j (face X z.down) (E.pull j d.i (E.pull j d.proj (E.pull j f a)))
    rw [← AddMonoidHom.comp_apply, ← E.composition, ← AddMonoidHom.comp_apply,
      ← E.composition, ← AddMonoidHom.comp_apply, ← E.composition]
    cases z with
    | up z =>
      change E.pull j (d.l.comp (face X z)) a =
        E.pull j (d.proj.comp (d.i.comp (face X z))) (E.pull j f a)
      cases z
      · rw [E.homotopy j _ _ (Cofiber.hom d.start),d.left,E.identity]; rfl
      · rw [E.homotopy j _ _ (Cofiber.hom d.finish),d.right,E.identity]; exact h.symm
  obtain ⟨y,hy,_⟩ := glueClasses E j d.l d.r d.sq d.D d.F d.comm
    (suspensionCW _) (suspensionCW _) a b compat
  exact ⟨y,hy⟩

lemma pullAssemble (E : Theory.{u}) (j : ℤ) {J : Type u} [Nonempty J]
    (Y : J → CW.{u}) (p q : ∀ i, BasedMap (Y i).val U.val)
    (a : E.H j U) (h : ∀ i, E.pull j (p i) a = E.pull j (q i) a) :
    E.pull j (assemble Y p) a = E.pull j (assemble Y q) a := by
  apply (E.wedge j Y (wedgeCW Y)).1
  funext i
  change E.pull j (summand Y i) (E.pull j (assemble Y p) a) =
    E.pull j (summand Y i) (E.pull j (assemble Y q) a)
  rw [← AddMonoidHom.comp_apply, ← E.composition, ← AddMonoidHom.comp_apply, ← E.composition]
  exact h i

abbrev levels (Z : ℕ → CW.{u}) := fun i : ULift.{u} ℕ => Z i.down
abbrev slices (Z : ℕ → CW.{u}) := wedgeObj (levels Z)
abbrev slice (Z : ℕ → CW.{u}) (n : ℕ) : BasedMap (Z n).val (slices Z).val :=
  summand (levels Z) ⟨n⟩

def shiftMap (Z : ℕ → CW.{u}) (t : ∀ n, BasedMap (Z n).val (Z (n+1)).val) :=
  assemble (levels Z) (fun i => (slice Z (i.down+1)).comp (t i.down))

lemma telescopeClass (E : Theory.{u}) (j : ℤ) (Z : ℕ → CW.{u})
    (t : ∀ n, BasedMap (Z n).val (Z (n+1)).val)
    (v : ∀ n, E.H j (Z n)) (compat : ∀ n, E.pull j (t n) (v (n+1)) = v n)
    (T : CW.{u}) (u : BasedMap (slices Z).val T.val)
    (d : CylinderSquare (.id _) (shiftMap Z t) T u) :
    ∃ a : E.H j T, ∀ n, E.pull j (u.comp (slice Z n)) a = v n := by
  obtain ⟨b,hb⟩ := prescribe E j (levels Z) (fun i => v i.down)
  have hv (n) : E.pull j (slice Z n) b = v n := hb ⟨n⟩
  have h : E.pull j (X := slices Z) (Y := slices Z) (.id _) b = E.pull j (shiftMap Z t) b := by
    rw [E.identity]
    apply (E.wedge j (levels Z) (wedgeCW _)).1
    funext i
    change E.pull j (slice Z i.down) b =
      E.pull j (slice Z i.down) (E.pull j (shiftMap Z t) b)
    rw [hv,← AddMonoidHom.comp_apply, ← E.composition]
    change _ = E.pull j ((slice Z (i.down+1)).comp (t i.down)) b
    rw [E.composition,AddMonoidHom.comp_apply,hv,compat]
  obtain ⟨a,ha⟩ := d.extend E j b h
  refine ⟨a,fun n => ?_⟩
  rw [E.composition,AddMonoidHom.comp_apply,ha,hv]

structure Relation (E : Theory.{u}) (j : ℤ) (U : CW.{u}) (a : E.H j U) where
  degree : ℕ
  lhs : BasedMap (S degree).val U.val
  rhs : BasedMap (S degree).val U.val
  same : E.pull j lhs a = E.pull j rhs a

instance (E : Theory.{u}) (j : ℤ) (U : CW.{u}) (a : E.H j U) :
    Nonempty (Relation E j U a) :=
  ⟨⟨0,.const _ _,.const _ _,rfl⟩⟩

abbrev sources (E : Theory.{u}) (j : ℤ) (U : CW.{u}) (a : E.H j U) :=
  fun i : Relation E j U a => S.{u} i.degree

lemma relationStep (E : Theory.{u}) (j : ℤ) (U : CW.{u}) (a : E.H j U)
    (P : CW.{u}) (k : BasedMap U.val P.val)
    (d : CylinderSquare (assemble (sources E j U a) Relation.lhs)
      (assemble (sources E j U a) Relation.rhs) P k) :
    (∃ b : E.H j P, E.pull j k b = a) ∧
      ∀ n (p q : BasedMap (S n).val U.val), E.pull j p a = E.pull j q a →
        CofiberSpec.cls (k.comp p) = CofiberSpec.cls (k.comp q) := by
  refine ⟨d.extend E j a (pullAssemble E j _ _ _ a (fun i => i.same)),?_⟩
  intro n p q h
  exact congrArg (CofiberSpec.pull (summand (sources E j U a) ⟨n,p,q,h⟩) P.val)
    d.equalizes

open JointTopology
lemma straighten (t : BasedMap X.val U.val) (ht : subcomplex (Z := X) (K := U) t)
    (p : BasedMap U.val V.val) (q : BasedMap X.val V.val)
    (h : CofiberSpec.cls (p.comp t) = CofiberSpec.cls q) :
    ∃ p' : BasedMap U.val V.val, p'.comp t = q ∧ CofiberSpec.cls p' = CofiberSpec.cls p := by
  obtain ⟨he,c,A,e⟩ := ht
  let := c.val
  let s : BasedMap (part U c A) U.val := inc U c A
  have hs : range s.hom ⊆ range t.hom := by
    rw [e]
    rintro _ ⟨z,rfl⟩
    exact z.property
  obtain ⟨g,hg⟩ := factorBased t he s hs
  obtain ⟨H⟩ := Cofiber.hom h
  have e₀ : ((p.comp t).hom.comp g.hom) =
      p.hom.comp (P202Specs.Topology.HomotopyExtension.subcomplexInclusion A.val) := by
    exact congrArg (fun z => (p.comp z).hom) hg
  let L : (p.hom.comp (P202Specs.Topology.HomotopyExtension.subcomplexInclusion A.val)).Homotopy
      (q.hom.comp g.hom) :=
    { toContinuousMap := (H.toHomotopy.compContinuousMap g.hom).toContinuousMap
      map_zero_left := fun x => (H.apply_zero _).trans (DFunLike.congr_fun e₀ x)
      map_one_left := fun x => H.apply_one _ }
  obtain ⟨F,G,hG⟩ := P202.Topology.cwHomotopyExtension U.val V.val A.val p.hom _ L
  have gt (x : X.val) : ∃ y : part U c A, s y = t x ∧ g y = x := by
    let y : part U c A := ⟨t x, e ▸ mem_range_self (f := t.hom) x⟩
    exact ⟨y,rfl,he.injective (congrArg (fun z => z.hom y) hg)⟩
  have trace (r : I) (x : X.val) : G (r,t x) = H (r,x) := by
    obtain ⟨y,hy,hx⟩ := gt x
    rw [← hy]
    exact (hG r y).trans (congrArg (fun z => H (r,z)) hx)
  have hp (r : I) : G (r,U.val.point) = p U.val.point := by
    rw [← t.point_eq,trace]
    exact H.eq_fst r (mem_singleton _)
  let p' : BasedMap U.val V.val :=
    ⟨F, (G.apply_one _).symm.trans ((hp 1).trans p.point_eq)⟩
  refine ⟨p', BasedMap.ext fun x => (G.apply_one _).symm.trans
    ((trace 1 x).trans (H.apply_one _)), ?_⟩
  symm
  exact Cofiber.rel G.toContinuousMap G.apply_zero G.apply_one
    (fun r => (hp r).trans p.point_eq)

lemma strictTower (Z : ℕ → CW.{u}) (t : ∀ n, BasedMap (Z n).val (Z (n+1)).val)
    (ht : ∀ n, subcomplex (Z := Z n) (K := Z (n+1)) (t n))
    (T : CW.{u}) (u : BasedMap (slices Z).val T.val)
    (d : CylinderSquare (.id _) (shiftMap Z t) T u) :
    ∃ p : ∀ n, BasedMap (Z n).val T.val, (∀ n, (p (n+1)).comp (t n) = p n) ∧
      ∀ n, CofiberSpec.cls (p n) = CofiberSpec.cls (u.comp (slice Z n)) := by
  let f := fun n => u.comp (slice Z n)
  let R := fun n => {g : BasedMap (Z n).val T.val // CofiberSpec.cls g = CofiberSpec.cls (f n)}
  have step (n) (a : R n) : ∃ b : R (n+1), b.val.comp (t n) = a.val := by
    have h : CofiberSpec.cls (f n) = CofiberSpec.cls ((f (n+1)).comp (t n)) :=
      congrArg (CofiberSpec.pull (slice Z n) T.val) d.equalizes
    obtain ⟨b,hb,hb'⟩ := straighten (t n) (ht n) (f (n+1)) a.val
      (h.symm.trans a.property.symm)
    exact ⟨⟨b,hb'⟩,hb⟩
  choose next hn using step
  let p : ∀ n, R n := Nat.rec (motive := R) ⟨f 0,rfl⟩ next
  exact ⟨fun n => (p n).val,fun n => hn n (p n),fun n => (p n).property⟩

def extendsCells {Z Y : CW.{u}} (c : Spaces.basedCells Z.val)
    (d : Spaces.basedCells Y.val) (f : BasedMap Z.val Y.val) : Prop :=
  letI := c.val
  letI := d.val
  HCWGlueSpec.SubcomplexMap f.hom

lemma extendsCells.sub {Z Y : CW.{u}} {c : Spaces.basedCells Z.val}
    {d : Spaces.basedCells Y.val} {f : BasedMap Z.val Y.val}
    (h : extendsCells c d f) : subcomplex (Z := Z) (K := Y) f := by
  let := c.val
  let := d.val
  obtain ⟨hi,B,hB,_⟩ := h
  refine ⟨hi.isEmbedding,d,⟨B,?_⟩,hB.symm⟩
  rw [hB]
  exact ⟨_,f.point_eq⟩

open private colimit from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2

lemma towerUnion (E : Theory.{u}) (j : ℤ) (Z : CW.{u}) (z : E.H j Z)
    (X : ℕ → CW.{u}) (c : ∀ m, Spaces.basedCells (X m).val)
    (conn : ∀ m, PathConnectedSpace (X m).val)
    (t : ∀ m, BasedMap (X m).val (X (m+1)).val)
    (ht : ∀ m, extendsCells (c m) (c (m+1)) (t m))
    (v : ∀ m, E.H j (X m)) (compat : ∀ m, E.pull j (t m) (v (m+1)) = v m)
    (f : BasedMap Z.val (X 0).val) (cz : Spaces.basedCells Z.val)
    (hf : extendsCells cz (c 0) f) (hz : E.pull j f (v 0) = z)
    (surj : ∀ n, Function.Surjective (evaluate E j (S n) (X 0) (v 0)))
    (kill : ∀ m n (p q : BasedMap (S n).val (X m).val), E.pull j p (v m) = E.pull j q (v m) →
      CofiberSpec.cls ((t m).comp p) = CofiberSpec.cls ((t m).comp q))
    (T : CW.{u}) (u : BasedMap (slices X).val T.val)
    (d : CylinderSquare (.id _) (shiftMap X t) T u) :
    ∃ (K : CW.{u}) (i : BasedMap Z.val K.val) (a : E.H j K),
      PathConnectedSpace K.val ∧ subcomplex (Z := Z) (K := K) i ∧
      E.pull j i a = z ∧ universal E j K a := by
  obtain ⟨b,hb⟩ := telescopeClass E j X t v compat T u d
  obtain ⟨p,hp,he⟩ := strictTower X t (fun n => (ht n).sub) T u d
  let Y := fun n => ↥(X n).val
  let : ∀ n, CWStructure (Y n) := fun n => (c n).val
  have hs : ∀ n, HCWGlueSpec.SubcomplexMap (t n).hom := ht
  obtain ⟨W,top,r,g,inj,comm,cover,fin,hg⟩ := colimit Y (fun n => (t n).hom)
    (fun n => (hs n).1.injective) (fun n => (p n).hom)
    (fun n => congrArg BasedMap.hom (hp n))
  obtain ⟨cw,emb,charts⟩ := HCWGlue.unionCW Y _ hs W r inj comm cover fin
  let w := r 0 (X 0).val.point
  have hw (n) : r n (X n).val.point = w := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← (t n).point_eq]
      exact (DFunLike.congr_fun (comm n) _).trans ih
  have cell : ∃ a : Cell W 0, w ∈ openCell W 0 a := by
    obtain ⟨a,x,hx⟩ := (c 0).property
    obtain ⟨_,A,_,e,h⟩ := emb 0
    refine ⟨(e 0 a).val,x,?_⟩
    exact (DFunLike.congr_fun (h 0 a) _).trans (congrArg (r 0) hx)
  let B := based W w
  let ck : Spaces.basedCells B := ⟨cw,cell⟩
  let K : CW := ⟨B,⟨C1_6.cwGenerated W,(weakHausdorff_of_t2 (A := W))⟩,⟨ck⟩⟩
  let i : ∀ n, BasedMap (X n).val K.val := fun n => ⟨r n, hw n⟩
  let l : BasedMap K.val T.val :=
    ⟨g,(DFunLike.congr_fun (hg 0) _).trans (p 0).point_eq⟩
  let a := E.pull j l b
  have ha (n) : E.pull j (i n) a = v n := by
    unfold a
    have e : l.comp (i n) = p n := BasedMap.ext (DFunLike.congr_fun (hg n))
    rw [← AddMonoidHom.comp_apply, ← E.composition,e,E.homotopy j _ _ (Cofiber.hom (he n)),hb]
  refine ⟨K,(i 0).comp f,a,?_,?_,?_,?_⟩
  · have joined (x : W) : Joined w x := by
      obtain ⟨n,y,rfl⟩ := cover x
      let := conn n
      rw [← hw n]
      exact (PathConnectedSpace.joined (X n).val.point y).map (r n).continuous
    exact ⟨⟨w⟩,fun x y => (joined x).symm.trans (joined y)⟩
  · let := cz.val
    have h₁ : HCWCylinder.EndMap f.hom := ⟨f.hom.continuous,hf⟩
    have h₂ : HCWCylinder.EndMap (r 0) := ⟨(r 0).continuous,emb 0⟩
    obtain ⟨_,H⟩ := HCWCylinder.compEnd h₂ h₁
    exact extendsCells.sub (Z := Z) (Y := K) (c := cz) (d := ck) H
  · rw [E.composition,AddMonoidHom.comp_apply,ha,hz]
  · refine universalUnion E j K a X v i (fun n => (emb n).1.isEmbedding) ?_ ck ?_ ha surj
      (fun n => ⟨t n,BasedMap.ext (DFunLike.congr_fun (comm n)),kill n⟩)
    · apply monotone_nat_of_le_succ
      rintro n _ ⟨x,rfl⟩
      exact ⟨t n x,DFunLike.congr_fun (comm n) x⟩
    · intro n b'
      obtain ⟨m,bm,eb⟩ := charts n b'
      refine ⟨m,?_⟩
      rintro _ ⟨x,rfl⟩
      exact ⟨_,(DFunLike.congr_fun eb (interiorInclusion n x)).symm⟩

lemma connectedWedge {J : Type u} [Nonempty J] (X : J → CW.{u})
    (h : ∀ i, PathConnectedSpace (X i).val) : PathConnectedSpace (wedgeObj X).val := by
  let W := (wedgeObj X).val
  have joined (x : W) : Joined W.point x := by
    induction x using Quot.ind with
    | _ z =>
      rcases z with _|⟨i,x⟩
      · exact Joined.refl _
      · let := h i
        have p := (PathConnectedSpace.joined (X i).val.point x).map (summand X i).hom.continuous
        rw [(summand X i).point_eq] at p
        exact p
  exact ⟨⟨W.point⟩,fun x y => (joined x).symm.trans (joined y)⟩

lemma connectedS (n : ℕ) : PathConnectedSpace (S.{u} n).val := by
  obtain ⟨q,hq,_⟩ := sphereComparison.{u} n
  have line (x : I) : Joined (0 : I) x :=
    ⟨⟨⟨fun t => t * x,continuous_id.mul continuous_const⟩,zero_mul _,one_mul _⟩⟩
  let : PathConnectedSpace I := ⟨⟨0⟩,fun x y => (line x).symm.trans (line y)⟩
  exact (Homeomorph.ulift.symm.isQuotientMap.comp hq).surjective.pathConnectedSpace
    (continuous_uliftUp.comp q.continuous)

structure Stage (E : Theory.{u}) (j : ℤ) where
  X : CW.{u}
  c : Spaces.basedCells X.val
  conn : PathConnectedSpace X.val
  a : E.H j X

lemma initialStage (E : Theory.{u}) (j : ℤ) (Z : CW.{u}) (hZ : PathConnectedSpace Z.val)
    (z : E.H j Z) :
    ∃ (B : Stage E j) (f : BasedMap Z.val B.X.val) (cz : Spaces.basedCells Z.val),
      extendsCells (Z := Z) (Y := B.X) cz B.c f ∧ E.pull j f B.a = z ∧
      ∀ n, Function.Surjective (evaluate E j (S n) B.X B.a) := by
  let J := Option (Σ n, E.H j (S n))
  let X : J → CW.{u} := fun i => i.elim Z (fun t => S t.1)
  let v : ∀ i, E.H j (X i) := fun i => by
    cases i with
    | none => exact z
    | some t => exact t.2
  have conn : ∀ i, PathConnectedSpace (X i).val := by
    rintro (_|t)
    · exact hZ
    · exact connectedS _
  let c := fun i => (X i).property.2.some
  obtain ⟨d,hd⟩ := (wedgeCells X c).2
  obtain ⟨a,h⟩ := prescribe E j X v
  let B : Stage E j := ⟨wedgeObj X,d,connectedWedge X conn,a⟩
  refine ⟨B,summand X none,c none,hd none,h none,fun n b => ?_⟩
  exact ⟨CofiberSpec.cls (summand X (some ⟨n,b⟩)),h (some ⟨n,b⟩)⟩

/-- Purely topological construction needed in both uses of the reduced cylinder. -/
def cylinderConstruction : Prop :=
  ∀ (X U : CW.{u}) (c : Spaces.basedCells U.val), PathConnectedSpace U.val →
    ∀ f g : BasedMap X.val U.val,
    ∃ (P : CW.{u}) (k : BasedMap U.val P.val) (d : Spaces.basedCells P.val),
      PathConnectedSpace P.val ∧ extendsCells (Z := U) (Y := P) c d k ∧
        Nonempty (CylinderSquare f g P k)

lemma reduction (geom : cylinderConstruction.{u}) : BrownSpec.enlargement.{u} := by
  intro E j Z hZ z
  obtain ⟨B,f,cz,hf,hz,surj⟩ := initialStage E j Z hZ z
  have step (R : Stage E j) :
      ∃ (D : Stage E j) (t : BasedMap R.X.val D.X.val),
        extendsCells R.c D.c t ∧ E.pull j t D.a = R.a ∧
        ∀ n (p q : BasedMap (S n).val R.X.val), E.pull j p R.a = E.pull j q R.a →
          CofiberSpec.cls (t.comp p) = CofiberSpec.cls (t.comp q) := by
    let Y := sources E j R.X R.a
    obtain ⟨P,k,d,conn,hk,⟨sq⟩⟩ := geom (wedgeObj Y) R.X R.c R.conn
      (assemble Y Relation.lhs) (assemble Y Relation.rhs)
    obtain ⟨⟨b,hb⟩,kill⟩ := relationStep E j R.X R.a P k sq
    exact ⟨⟨P,d,conn,b⟩,k,hk,hb,kill⟩
  let R : ℕ → Stage E j := Nat.rec B (fun _ r => (step r).choose)
  have seq (n : ℕ) : ∃ t : BasedMap (R n).X.val (R (n+1)).X.val,
      extendsCells (R n).c (R (n+1)).c t ∧ E.pull j t (R (n+1)).a = (R n).a ∧
      ∀ m (p q : BasedMap (S m).val (R n).X.val),
        E.pull j p (R n).a = E.pull j q (R n).a →
          CofiberSpec.cls (t.comp p) = CofiberSpec.cls (t.comp q) :=
    (step (R n)).choose_spec
  choose t ht compat kill using seq
  let X := fun n => (R n).X
  have conn : PathConnectedSpace (slices X).val :=
    connectedWedge (levels X) (fun i => (R i.down).conn)
  obtain ⟨T,u,_,_,_,⟨sq⟩⟩ := geom (slices X) (slices X) (slices X).property.2.some conn
    (.id _) (shiftMap X t)
  exact towerUnion E j Z z X (fun n => (R n).c) (fun n => (R n).conn)
    t ht (fun n => (R n).a) compat f cz hf hz surj kill T u sq

lemma basedCellular (X U : CW.{u}) (a : Spaces.basedCells X.val)
    (c : Spaces.basedCells U.val) (p : BasedMap X.val U.val) :
    letI := a.val
    letI := c.val
    ∃ q : BasedMap X.val U.val, IsCellular q.hom ∧ CofiberSpec.cls q = CofiberSpec.cls p := by
  let := a.val
  let := c.val
  obtain ⟨A,hA⟩ := vertexSubcomplex {X.val.point} (by
    rintro _ (rfl : _ = X.val.point)
    exact a.property)
  have h : ∀ n : ℕ, MapsTo p.hom (A.carrier ∩ skeleton X.val n) (skeleton U.val n) := by
    rw [hA]
    rintro n _ ⟨(rfl : _ = X.val.point),_⟩
    rw [p.point_eq]
    obtain ⟨b,hb⟩ := c.property
    exact mem_iUnion₂.mpr ⟨0,by simp,mem_iUnion.mpr ⟨b,hb⟩⟩
  obtain ⟨q,hq,hh⟩ := Cellular.relativeCellular A p.hom h
  rw [hA] at hh
  obtain ⟨H⟩ := hh
  have e : q X.val.point = U.val.point := (H.apply_one _).symm.trans
    ((H.eq_fst 1 (mem_singleton _)).trans p.point_eq)
  exact ⟨⟨q,e⟩,hq,Quotient.sound (show p.hom.HomotopicRel q _ from ⟨H⟩).symm⟩

lemma coneOfEmbedding (i : BasedMap A.val V.val) (hi : subcomplex (Z := A) (K := V) i)
    (p : BasedMap V.val Q.val) (hp : HCWQuotient.Presents (range i.hom) p.hom) :
    ∃ D : ConeModel i Q, D.fromCone.comp (coneInclusion i) = p ∧
      ∀ t a, D.fromCone (coneCylinder i (t,a)) = Q.val.point := by
  obtain ⟨he,c,B,e⟩ := hi
  let := c.val
  let Y := part V c B
  let k := inc V c B
  have hk : range k.hom = B.val.carrier := Subtype.range_coe
  have o : IsObject Y := by
    obtain ⟨d,eqv,h⟩ := CWTopology.induced B.val
    let : CWStructure Y := d
    refine ⟨⟨C1_6.cwGenerated Y,weakHausdorff_of_t2⟩,⟨d,?_⟩⟩
    obtain ⟨b,hb⟩ := c.property
    obtain ⟨m,a,ha⟩ := mem_iUnion₂.mp B.property
    have heq : (⟨0,b⟩ : Σ n, Cell V.val n) = ⟨m,a.val⟩ :=
      P202.Topology.CellularApproximation.cellIndex_unique hb ha
    have hmem : b ∈ B.val.cells 0 := by
      exact (congrArg (fun z : Σ n, Cell V.val n => z.2 ∈ B.val.cells z.1) heq).mpr a.property
    obtain ⟨z,hz⟩ := hb
    exact ⟨eqv 0 ⟨b,hmem⟩,z,Subtype.ext ((h _ _ _).trans hz)⟩
  let L : CW := ⟨Y,o⟩
  obtain ⟨s,hs⟩ := factorBased i he k (by rw [e,hk])
  obtain ⟨t,ht⟩ := factorBased k IsEmbedding.subtypeVal i (by rw [e,hk])
  have st (x) : s (t x) = x := he.injective
    ((congrArg (fun z => z.hom (t x)) hs).trans (congrArg (fun z => z.hom x) ht))
  have ts (x) : t (s x) = x := Subtype.ext
    ((congrArg (fun z => z.hom (s x)) ht).trans (congrArg (fun z => z.hom x) hs))
  let m := coneMap (A := A) (V := V) (U := L) (P := V) (i := i) (k := k)
    t (.id _) ht.symm
  let n := coneMap (A := L) (V := V) (U := A) (P := V) (i := k) (k := i)
    s (.id _) hs.symm
  have mn : m.comp n = .id _ := BasedMap.ext (Cofiber.coneInd k (fun _ => rfl)
    (fun r x => congrArg (fun y => coneCylinder k (r,y)) (ts x)))
  have nm : n.comp m = .id _ := BasedMap.ext (Cofiber.coneInd i (fun _ => rfl)
    (fun r x => congrArg (fun y => coneCylinder i (r,y)) (st x)))
  rw [e] at hp
  obtain ⟨D,hD,hc⟩ := coneOfQuotient V c B o p hp
  have left : ((D.fromCone.comp m).comp (n.comp D.toCone)).hom.HomotopicRel
      (BasedMap.id Q.val).hom {Q.val.point} := by
    change (D.fromCone.comp ((m.comp n).comp D.toCone)).hom.HomotopicRel _ _
    rw [mn]
    exact D.left
  have right : ((n.comp D.toCone).comp (D.fromCone.comp m)).hom.HomotopicRel
      (BasedMap.id _).hom {(mappingCone i).point} := by
    apply Cofiber.hom
    have h := congrArg (CofiberSpec.pull m (mappingCone i))
      (post n (show CofiberSpec.cls (D.toCone.comp D.fromCone) =
        CofiberSpec.cls (.id _) from Quotient.sound D.right))
    exact h.trans (congrArg CofiberSpec.cls nm)
  exact ⟨⟨n.comp D.toCone,D.fromCone.comp m,left,right⟩,hD,fun r x => hc r (t x)⟩

namespace Adjunction
open scoped Classical
variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [CWStructure Y]
  {B : Subcomplex Y} (b : C(B,Z))

def Space (_b : C(B,Z)) := Z ⊕ ↥(B.carrierᶜ : Set Y)

def base : Z → Space b := Sum.inl
def fresh : ↥(B.carrierᶜ : Set Y) → Space b := Sum.inr
def send (y : Y) : Space b :=
  if h : y ∈ B.carrier then base b (b ⟨y,h⟩) else fresh b ⟨y,h⟩
def total : Z ⊕ Y → Space b := Sum.elim (base b) (send b)
instance : TopologicalSpace (Space b) := TopologicalSpace.coinduced (total b) inferInstance

lemma onB (x : B) : send b x.val = base b (b x) := dite_eq_left x.property
lemma offB (y : ↥(B.carrierᶜ : Set Y)) : send b y.val = fresh b y := dite_eq_right y.property

lemma quotient : IsQuotientMap (total b) := by
  refine ⟨⟨rfl⟩,?_⟩
  rintro (z|y)
  · exact ⟨.inl z,rfl⟩
  · exact ⟨.inr y.val,offB b y⟩

lemma cont : Continuous (send b) := (quotient b).continuous.comp continuous_inr

lemma baseClosed : IsClosedEmbedding (base b) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    ((quotient b).continuous.comp continuous_inl) Sum.inl_injective ?_
  intro F hF
  apply (quotient b).isClosed_preimage.mp
  apply isClosed_sum_iff.mpr
  change IsClosed (base b ⁻¹' (base b '' F)) ∧ IsClosed (send b ⁻¹' (base b '' F))
  rw [preimage_image_eq _ (show Function.Injective (base b) from Sum.inl_injective)]
  refine ⟨hF,?_⟩
  have eq : send b ⁻¹' (base b '' F) = Subtype.val '' (b ⁻¹' F) := by
    ext y
    by_cases h : y ∈ B.carrier
    · rw [mem_preimage, show send b y = _ from onB b ⟨y,h⟩]
      constructor
      · rintro ⟨z,hz,e⟩
        exact ⟨⟨y,h⟩, (show b ⟨y,h⟩ ∈ F from mem_of_eq_of_mem (Sum.inl.inj e).symm hz),rfl⟩
      · rintro ⟨⟨z,hz⟩,he,rfl⟩
        exact ⟨_,he,rfl⟩
    · constructor
      · rintro ⟨z,_,e⟩
        rw [show send b y = _ from offB b ⟨y,h⟩] at e
        cases e
      · rintro ⟨z,_,rfl⟩
        exact (h z.property).elim
  rw [eq]
  exact (CWTopology.closed B).isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage b.continuous)

lemma outside : IsOpenEmbedding (fresh b) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ Sum.inr_injective ?_
  · exact ((cont b).comp continuous_subtype_val).congr (offB b)
  intro F hF
  apply (quotient b).isOpen_preimage.mp
  apply isOpen_sum_iff.mpr
  change IsOpen (base b ⁻¹' (fresh b '' F)) ∧ IsOpen (send b ⁻¹' (fresh b '' F))
  have e₀ : base b ⁻¹' (fresh b '' F) = ∅ := eq_empty_of_forall_notMem (by
    rintro z ⟨y,_,e⟩; cases e)
  have e₁ : send b ⁻¹' (fresh b '' F) = Subtype.val '' F := by
    ext y
    constructor
    · rintro ⟨x,hx,e⟩
      by_cases h : y ∈ B.carrier
      · rw [show send b y = _ from onB b ⟨y,h⟩] at e
        cases e
      rw [show send b y = _ from offB b ⟨y,h⟩] at e
      exact ⟨x,hx,congrArg Subtype.val (Sum.inr.inj e)⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,(offB b x).symm⟩
  rw [e₀,e₁]
  exact ⟨isOpen_empty,(CWTopology.closed B).isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _ hF⟩

def desc (p : C(Z,ℝ)) (q : C(Y,ℝ)) (h : ∀ x : B, q x.val = p (b x)) : C(Space b,ℝ) := by
  let f : Space b → ℝ := Sum.elim p (fun y => q y.val)
  have e : f ∘ total b = Sum.elim p q := by
    funext z
    rcases z with x|y
    · rfl
    change f (send b y) = q y
    unfold send
    split
    · exact (h _).symm
    · rfl
  exact ⟨f,(quotient b).continuous_iff.mpr (e.symm ▸ p.continuous.sumElim q.continuous)⟩

variable [CWStructure Z]
lemma hausdorff : T2Space (Space b) := by
  let : ParacompactSpace Y := CWParacompact.base Y
  let : ParacompactSpace Z := CWParacompact.base Z
  let : T2Space Y := CWStructure.hausdorff
  let : T2Space Z := CWStructure.hausdorff
  have outsideSep (x : ↥(B.carrierᶜ : Set Y)) :
      ∃ f : C(Space b,ℝ), ∀ z, f (base b z) ≠ f (fresh b x) := by
    obtain ⟨q,h,k,_⟩ := exists_continuous_zero_one_of_isClosed (CWTopology.closed B)
      (isClosed_singleton (x := x.val)) (disjoint_singleton_right.mpr x.property)
    refine ⟨desc b 0 q (fun y => h y.property),fun z => ?_⟩
    change (0 : ℝ) ≠ q x.val
    exact ne_of_eq_of_ne rfl (ne_of_ne_of_eq zero_ne_one (k (mem_singleton _)).symm)
  have separate (x y : Space b) (hne : x ≠ y) : ∃ f : C(Space b,ℝ), f x ≠ f y := by
    rcases x with x|x <;> rcases y with y|y
    · obtain ⟨p,h,k,_⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton (x := x)) (isClosed_singleton (x := y))
        (disjoint_singleton.mpr (fun e => hne (congrArg (base b) e)))
      obtain ⟨q,hq⟩ := (p.comp b).exists_restrict_eq (CWTopology.closed B)
      refine ⟨desc b p q (DFunLike.congr_fun hq),?_⟩
      change p x ≠ p y
      exact ne_of_eq_of_ne (h (mem_singleton x))
        (ne_of_ne_of_eq zero_ne_one (k (mem_singleton y)).symm)
    · obtain ⟨f,h⟩ := outsideSep y
      exact ⟨f,h x⟩
    · obtain ⟨f,h⟩ := outsideSep x
      exact ⟨f,(h y).symm⟩
    · obtain ⟨q,h,k,_⟩ := exists_continuous_zero_one_of_isClosed
        ((isClosed_singleton (x := x.val)).union (CWTopology.closed B)) (isClosed_singleton (x := y.val))
        (disjoint_singleton_right.mpr (by
          rintro (e|h)
          · exact hne (congrArg (fresh b) (Subtype.ext (mem_singleton_iff.mp e).symm))
          · exact y.property h))
      refine ⟨desc b 0 q (fun a => h (Or.inr a.property)),?_⟩
      change q x.val ≠ q y.val
      exact ne_of_eq_of_ne (h (Or.inl rfl))
        (ne_of_ne_of_eq zero_ne_one (k (mem_singleton _)).symm)
  apply (t2Space_iff _).mpr
  intro x y h
  obtain ⟨f,hf⟩ := separate x y h
  obtain ⟨L,R,hl,hr,hx,hy,hd⟩ := t2_separation hf
  exact ⟨_,_,hl.preimage f.continuous,hr.preimage f.continuous,hx,hy,hd.preimage f⟩

local instance cells : CellStructure (Space b) where
  Cell n := Cell Z n ⊕ {a : Cell Y n // a ∉ B.cells n}
  characteristic n := Sum.elim
    (fun a => ⟨_, (baseClosed b).continuous.comp (characteristic Z n a).continuous⟩)
    (fun a => ⟨_, (cont b).comp (characteristic Y n a.val).continuous⟩)

lemma away {n} {a : Cell Y n} (h : a ∉ B.cells n) (x : OpenDisk n) :
    interiorMap Y n a x ∉ B.carrier :=
  fun k => h (P202.Topology.HomotopyExtension.selected_of_openCell_mem B a ⟨x,rfl⟩ k)

lemma freshOpen {n} (a : {a : Cell Y n // a ∉ B.cells n}) (x : OpenDisk n) :
    interiorMap (Space b) n (Sum.inr a) x = fresh b ⟨_,away a.property x⟩ :=
  offB b ⟨interiorMap Y n a.val x,away a.property x⟩

lemma interiors (n) (a : Cell (Space b) n) :
    IsEmbedding (interiorMap (Space b) n a) := by
  rcases a with a|a
  · exact (baseClosed b).isEmbedding.comp (CWStructure.interior_embedding n a)
  let f : OpenDisk n → ↥(B.carrierᶜ : Set Y) := fun x => ⟨_,away a.property x⟩
  have h : IsEmbedding f := IsEmbedding.of_comp
    ((CWStructure.interior_embedding n a.val).continuous.subtype_mk _)
    continuous_subtype_val (CWStructure.interior_embedding n a.val)
  rw [show interiorMap (Space b) n (Sum.inr a) = fresh b ∘ f from funext (freshOpen b a)]
  exact (outside b).isEmbedding.comp h

lemma disjoint : (univ : Set (Σ n, Cell (Space b) n)).PairwiseDisjoint
    (fun p => openCell (Space b) p.1 p.2) := by
  rintro ⟨n,c⟩ _ ⟨m,d⟩ _ ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  apply ne
  rcases c with c|c <;> rcases d with d|d
  · have eq : (⟨n,c⟩ : Σ n, Cell Z n) = ⟨m,d⟩ :=
      P202.Topology.CellularApproximation.cellIndex_unique ⟨x,rfl⟩
        ⟨y,(baseClosed b).injective h⟩
    cases eq
    rfl
  · rw [freshOpen] at h
    cases h
  · rw [freshOpen] at h
    cases h
  · rw [freshOpen,freshOpen] at h
    have eq : (⟨n,c.val⟩ : Σ n, Cell Y n) = ⟨m,d.val⟩ :=
      P202.Topology.CellularApproximation.cellIndex_unique ⟨x,rfl⟩
        ⟨y,congrArg Subtype.val ((outside b).injective h)⟩
    rcases c with ⟨c,hc⟩
    rcases d with ⟨d,hd⟩
    cases eq
    rfl

lemma cover : ⋃ n, ⋃ a, openCell (Space b) n a = univ := by
  apply eq_univ_of_forall
  rintro (z|y)
  · obtain ⟨⟨n,a⟩,x,hx⟩ := HCells.selectCell z
    exact mem_iUnion₂.mpr ⟨n,.inl a,x,congrArg (base b) hx⟩
  · obtain ⟨⟨n,a⟩,x,hx⟩ := HCells.selectCell y.val
    have ha : a ∉ B.cells n := fun h => y.property (mem_iUnion₂.mpr ⟨n,⟨a,h⟩,x,hx⟩)
    exact mem_iUnion₂.mpr ⟨n,.inr ⟨a,ha⟩,x,(congrArg (send b) hx).trans (offB b y)⟩

def CellularOn : Prop := ∀ (n : ℕ) (x : B), x.val ∈ skeleton Y n → b x ∈ skeleton Z n

lemma boundary (hb : CellularOn b) (n) (a : Cell (Space b) n) :
    MapsTo (boundaryMap (Space b) n a) univ (skeletonLT (Space b) n) := by
  have lower (z : Z) (hz : z ∈ skeletonLT Z n) : base b z ∈ skeletonLT (Space b) n := by
    obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp hz
    obtain ⟨c,x,hx⟩ := mem_iUnion.mp h
    exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr ⟨.inl c,x,congrArg (base b) hx⟩⟩
  intro z _
  rcases a with a|a
  · exact lower _ (CWStructure.boundary_lands n a (mem_univ z))
  let y := boundaryMap Y n a.val z
  change send b y ∈ _
  obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp (CWStructure.boundary_lands n a.val (mem_univ z))
  obtain ⟨c,hc⟩ := mem_iUnion.mp h
  by_cases k : c ∈ B.cells m
  · let x : B := ⟨y,mem_iUnion₂.mpr ⟨m,⟨c,k⟩,hc⟩⟩
    rw [show send b y = _ from onB b x]
    apply lower
    obtain ⟨l,hl,hl'⟩ := mem_iUnion₂.mp (hb m x (mem_iUnion₂.mpr ⟨m,le_rfl,mem_iUnion.mpr ⟨c,hc⟩⟩))
    exact mem_iUnion₂.mpr ⟨l,by omega,hl'⟩
  obtain ⟨w,hw⟩ := hc
  exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr ⟨.inr ⟨c,k⟩,w,congrArg (send b) hw⟩⟩

lemma finite (n) (c : Cell (Space b) n) : ∃ F : Finset (Σ m, Cell (Space b) m),
    closedCell (Space b) n c ⊆ ⋃ d ∈ F, openCell (Space b) d.1 d.2 := by
  let : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hK : IsCompact (closedCell (Space b) n c) :=
    isCompact_range (characteristic (Space b) n c).continuous
  obtain ⟨A,hA,h⟩ := Cellular.compactSubset _ ((baseClosed b).isCompact_preimage hK)
  let L : (Σ m, Cell Z m) → Σ m, Cell (Space b) m := fun p => ⟨p.1,Sum.inl p.2⟩
  let G := hA.toFinset.image L
  have baseMem (z : Z) (hz : base b z ∈ closedCell (Space b) n c) :
      base b z ∈ ⋃ d ∈ G, openCell (Space b) d.1 d.2 := by
    obtain ⟨m,a,x,hx⟩ := mem_iUnion₂.mp (h hz)
    have ha : (⟨m,a.val⟩ : Σ m, Cell Z m) ∈ hA.toFinset := hA.mem_toFinset.mpr a.property
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem L ha,x,congrArg (base b) hx⟩
  rcases c with c|c
  · refine ⟨G,?_⟩
    rintro _ ⟨x,rfl⟩
    exact baseMem (characteristic Z n c x) ⟨x,rfl⟩
  obtain ⟨F,hF⟩ := CWStructure.closure_finite n c.val
  let R : (Σ m, Cell Y m) → Σ m, Cell (Space b) m := fun p =>
    if hp : p.2 ∈ B.cells p.1 then ⟨n,Sum.inr c⟩ else ⟨p.1,Sum.inr ⟨p.2,hp⟩⟩
  refine ⟨G ∪ F.image R,?_⟩
  rintro _ ⟨x,rfl⟩
  let y := characteristic Y n c.val x
  change send b y ∈ _
  by_cases hy : y ∈ B.carrier
  · have e : send b y = base b (b ⟨y,hy⟩) := onB b ⟨y,hy⟩
    rw [e]
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (baseMem _ (e ▸ (show send b y ∈
      closedCell (Space b) n (Sum.inr c) from ⟨x,rfl⟩)))
    exact mem_iUnion₂.mpr ⟨p,Finset.mem_union_left _ hp,hx⟩
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (hF ⟨x,rfl⟩)
  have hn : p.2 ∉ B.cells p.1 := fun h => hy (mem_iUnion₂.mpr ⟨_,⟨_,h⟩,hx⟩)
  obtain ⟨w,hw⟩ := hx
  refine mem_iUnion₂.mpr ⟨R p,Finset.mem_union_right _ (Finset.mem_image_of_mem R hp),?_⟩
  rw [show R p = ⟨p.1,Sum.inr ⟨p.2,hn⟩⟩ from dite_eq_right hn]
  exact ⟨w,congrArg (send b) hw⟩

lemma weak (F : Set (Space b)) : IsClosed F ↔
    ∀ n c, IsClosed (characteristic (Space b) n c ⁻¹' F) := by
  refine ⟨fun h n c => h.preimage (characteristic _ n c).continuous,fun h => ?_⟩
  apply (quotient b).isClosed_preimage.mp
  apply isClosed_sum_iff.mpr
  have hz : IsClosed (base b ⁻¹' F) :=
    (CWStructure.weak_topology _).mpr (fun n c => h n (Sum.inl c))
  refine ⟨hz, (CWStructure.weak_topology (send b ⁻¹' F)).mpr ?_⟩
  intro n c
  by_cases hc : c ∈ B.cells n
  · let f : C(Disk n,B) := ⟨fun z => ⟨_,P202.Topology.CellularApproximation.selected_disk_mem
      B c hc z⟩,(characteristic Y n c).continuous.subtype_mk _⟩
    have e : send b ∘ characteristic Y n c = base b ∘ b ∘ f := funext fun z => onB b (f z)
    rw [← preimage_comp,e]
    exact hz.preimage (b.continuous.comp f.continuous)
  exact h n (Sum.inr ⟨c,hc⟩)

@[instance_reducible] def cw (hb : CellularOn b) : CWStructure (Space b) :=
  letI := hausdorff b
  P202.Topology.cwStructureOfWeak (interiors b) (disjoint b) (cover b) (boundary b hb)
    (finite b) (weak b)

lemma preserves (hb : CellularOn b) :
    letI := cw b hb
    HCWCylinder.EndMap (base b) :=
  letI := cw b hb
  HCWCylinder.endOf (baseClosed b) (fun _ c => ⟨Sum.inl c,fun _ => rfl⟩)

def collapseTo (a : B) : Space b → HCWQuotient.Collapse B.carrier :=
  Sum.elim (fun _ => HCWQuotient.proj B.carrier a.val)
    (fun y => HCWQuotient.proj B.carrier y.val)

omit [CWStructure Z] in
lemma collapseSend (a : B) (y : Y) :
    collapseTo b a (send b y) = HCWQuotient.proj B.carrier y := by
  unfold send
  split
  · exact Quotient.sound (Or.inr ⟨a.property,by assumption⟩)
  · rfl

omit [CWStructure Z] in
lemma collapseModel (a : B) :
    HCWQuotient.Presents (range (base b)) (collapseTo b a) := by
  have eq : collapseTo b a ∘ send b = HCWQuotient.proj B.carrier :=
    funext (collapseSend b a)
  have cp : Continuous (collapseTo b a) := by
    apply (quotient b).continuous_iff.mpr
    rw [show collapseTo b a ∘ total b = Sum.elim (fun _ : Z => HCWQuotient.proj B.carrier a.val) (collapseTo b a ∘ send b) by funext z; cases z <;> rfl]
    apply continuous_sumElim.mpr
    refine ⟨continuous_const,?_⟩
    rw [eq]
    exact (HCWQuotient.presents _).1.continuous
  refine ⟨IsQuotientMap.of_comp (cont b) cp (by rw [eq]; exact (HCWQuotient.presents _).1),?_⟩
  intro x y
  constructor
  · intro h
    rcases x with x|x <;> rcases y with y|y
    · exact .inr ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    · rcases ((HCWQuotient.presents B.carrier).2 a.val y.val).mp h with e|e
      · exact (y.property (e ▸ a.property)).elim
      · exact (y.property e.2).elim
    · rcases ((HCWQuotient.presents B.carrier).2 x.val a.val).mp h with e|e
      · exact (x.property (e.symm ▸ a.property)).elim
      · exact (x.property e.1).elim
    · have e := ((HCWQuotient.presents B.carrier).2 x.val y.val).mp h
      exact .inl (congrArg (fresh b) (Subtype.ext (e.resolve_right (fun k => x.property k.1))))
  · rintro (rfl|⟨⟨x,rfl⟩,⟨y,rfl⟩⟩) <;> rfl

omit [CWStructure Z] in
lemma connected (h : PathConnectedSpace Z)
    (touch : ∀ y : Y, ∃ x : B, Joined y x.val) : PathConnectedSpace (Space b) := by
  obtain ⟨z⟩ := h.nonempty
  have all (w : Space b) : Joined (base b z) w := by
    rcases w with w|y
    · exact (h.joined z w).map (baseClosed b).continuous
    obtain ⟨x,hx⟩ := touch y.val
    have e := hx.map (cont b)
    rw [onB,offB] at e
    exact ((h.joined z (b x)).map (baseClosed b).continuous).trans e.symm
  exact ⟨⟨base b z⟩,fun x y => (all x).symm.trans (all y)⟩
end Adjunction

structure IntervalModel (X : CW.{u}) where
  V : CW.{u}
  i : BasedMap (ends X).val V.val
  sub : subcomplex (Z := ends X) (K := V) i
  proj : BasedMap V.val X.val
  left : proj.comp (i.comp (face X false)) = .id _
  right : proj.comp (i.comp (face X true)) = .id _
  hom : CofiberSpec.cls (i.comp (face X false)) = CofiberSpec.cls (i.comp (face X true))
  touch : ∀ y : V.val, ∃ x : (ends X).val, Joined y (i x)

lemma eitherFace (X : CW.{u}) (y : (ends X).val) :
    (∃ x, y = face X false x) ∨ (∃ x, y = face X true x) := by
  induction y using Quot.ind with
  | _ z =>
    rcases z with _|⟨⟨b⟩,x⟩
    · exact Or.inl ⟨_,(face X false).point_eq.symm⟩
    cases b
    · exact Or.inl ⟨x,rfl⟩
    · exact Or.inr ⟨x,rfl⟩

def fork (p q : BasedMap X.val V.val) : BasedMap (ends X).val V.val :=
  assemble (fun _ : ULift.{u} Bool => X) (fun b => if b.down then q else p)

lemma forkClosed (p q : BasedMap X.val V.val)
    (hp : IsClosedEmbedding p.hom) (hq : IsClosedEmbedding q.hom)
    (cross : ∀ x y, p x = q y → x = X.val.point ∧ y = X.val.point) :
    IsClosedEmbedding (fork p q).hom := by
  have e (x y) (h : p x = q y) : face X false x = face X true y := by
    obtain ⟨rfl,rfl⟩ := cross x y h
    exact (face X false).point_eq.trans (face X true).point_eq.symm
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (fork p q).hom.continuous ?_ ?_
  · intro a b h
    rcases eitherFace X a with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
      rcases eitherFace X b with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact congrArg (face X false) (hp.injective h)
    · exact e x y h
    · exact (e y x h.symm).symm
    · exact congrArg (face X true) (hq.injective h)
  · intro F hF
    have eq : (fork p q).hom '' F = p.hom '' ((face X false).hom ⁻¹' F) ∪
        q.hom '' ((face X true).hom ⁻¹' F) := by
      ext y
      constructor
      · rintro ⟨a,ha,rfl⟩
        rcases eitherFace X a with ⟨x,rfl⟩|⟨x,rfl⟩
        · exact .inl ⟨x,ha,rfl⟩
        · exact .inr ⟨x,ha,rfl⟩
      · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
        · exact ⟨face X false x,hx,rfl⟩
        · exact ⟨face X true x,hx,rfl⟩
    rw [eq]
    exact (hp.isClosedMap _ (hF.preimage (face X false).hom.continuous)).union
      (hq.isClosedMap _ (hF.preimage (face X true).hom.continuous))

open HReplacements.Spec HCG.Spec
open P202.Topology.MappingCylinder in
lemma intervalExists (X : CW.{u}) : Nonempty (IntervalModel X) := by
  obtain ⟨c⟩ := X.property.2
  let := c.val
  let g := HCWCylinder.identityBased X.val.point
  obtain ⟨d,h₀,h₁⟩ := HCWCylinder.reduced g (fun _ _ h => h) (Cellular.point_mem_zero _ c)
  let Y := based (reducedCylinder g) (reducedTarget g X.val.point)
  obtain ⟨a,x,hx⟩ := c.property
  obtain ⟨b,hb⟩ := HCWCylinder.charts h₁ 0 a
  have ho : IsObject Y := by
    refine ⟨⟨C1_6.cwGenerated (reducedCylinder g),weakHausdorff_of_t2 (A := reducedCylinder g)⟩,⟨d,b,x,?_⟩⟩
    exact (hb _).trans (congrArg (reducedTarget g) hx)
  let V : CW := ⟨Y,ho⟩
  let p : BasedMap X.val V.val := ⟨⟨reducedIn g,h₀.choose⟩,HReplacements.reduced_track g 0⟩
  let q : BasedMap X.val V.val := ⟨⟨reducedTarget g,h₁.choose⟩,rfl⟩
  let r : BasedMap V.val X.val := ⟨⟨reducedProj g,HReplacements.continuous_reducedProj g⟩,rfl⟩
  let H : C(I × X.val,V.val) :=
    ⟨fun z => reduceCylinder g (cylinderPoint g.val (HCG.forgetK.symm z.swap)),
      continuous_quot_mk.comp (continuous_quot_mk.comp
        (continuous_inl.comp (HCWCylinder.kcont.comp continuous_swap)))⟩
  have endH (y) : H (1,y) = q y :=
    congrArg (reduceCylinder g) (Quot.sound (Glue.identify y))
  have cross (x y) (e : p x = q y) : x = X.val.point ∧ y = X.val.point := by
    rcases ((HCWCylinder.reducedPres g).2 (bottom g.val x) (top g.val y)).mp e with k|k
    · exact (zero_ne_one (α := I) (congrArg (height g.val) k)).elim
    exact ⟨HCWCylinder.bottomTrack _ _ _ k.1,HCWCylinder.topTrack _ _ _ k.2⟩
  obtain ⟨ep,sp⟩ := HCWCylinder.partOf h₀
  obtain ⟨eq,sq⟩ := HCWCylinder.partOf h₁
  obtain ⟨B,hB⟩ := HCWCylinder.unionPart sp sq
  have eB : range (fork p q).hom = B.carrier := by
    rw [hB]
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      rcases eitherFace X y with ⟨x,rfl⟩|⟨x,rfl⟩
      · exact .inl ⟨x,rfl⟩
      · exact .inr ⟨x,rfl⟩
    · rintro (⟨x,rfl⟩|⟨x,rfl⟩)
      · exact ⟨face X false x,rfl⟩
      · exact ⟨face X true x,rfl⟩
  let hc : Spaces.basedCells V.val := ⟨d,b,x,(hb _).trans (congrArg (reducedTarget g) hx)⟩
  have hsub : subcomplex (Z := ends X) (K := V) (fork p q) := by
    refine ⟨(forkClosed p q ep eq cross).isEmbedding,hc,⟨B,?_⟩,eB⟩
    exact (show reducedTarget g X.val.point ∈ B.carrier by rw [hB]; exact .inr ⟨_,rfl⟩)
  refine ⟨V,fork p q,hsub,r,BasedMap.ext (fun _ => rfl),BasedMap.ext (fun _ => rfl),
    Cofiber.rel H (fun _ => rfl) endH (HReplacements.reduced_track g),?_⟩
  intro y
  obtain ⟨w,rfl⟩ := (HCWCylinder.reducedPres g).1.surjective y
  induction w using Quot.ind with
  | _ z =>
    rcases z with ⟨y,t⟩|y
    · refine ⟨face X true y,?_⟩
      have line (z : I) : Joined (0 : I) z :=
        ⟨⟨⟨fun s => s * z,continuous_id.mul continuous_const⟩,zero_mul _,one_mul _⟩⟩
      have e := ((line t).symm.trans (line 1)).map
        (H.continuous.comp (continuous_id.prodMk (continuous_const (y := y))))
      change Joined (H (t,y)) (q y)
      rw [← endH y]
      exact e
    · exact ⟨face X true y,Joined.refl _⟩

lemma partCells (V : CW.{u}) (c : Spaces.basedCells V.val) (B : Spaces.pairs V.val c) :
    letI := c.val
    ∃ d : Spaces.basedCells (part V c B), letI := d.val
      ∀ (n : ℕ) (x : B.val), x.val ∈ skeleton V.val n →
        x ∈ skeleton (part V c B) n := by
  let := c.val
  obtain ⟨d,e,h⟩ := CWTopology.induced B.val
  have lift (m) (x : B.val) (a : Cell V.val m) (hx : x.val ∈ openCell V.val m a) :
      ∃ b : Cell B.val m, x ∈ openCell B.val m b := by
    have ha := P202.Topology.HomotopyExtension.selected_of_openCell_mem B.val a hx x.property
    obtain ⟨z,hz⟩ := hx
    exact ⟨e m ⟨a,ha⟩,z,Subtype.ext ((h m _ _).trans hz)⟩
  obtain ⟨a,ha⟩ := c.property
  refine ⟨⟨d,lift 0 ⟨_,B.property⟩ a ha⟩,?_⟩
  intro n x hx
  obtain ⟨m,hm,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨b,hb⟩ := mem_iUnion.mp hx
  exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr (lift m x b hb)⟩

lemma approximateAttachment (A V U : CW.{u}) (i : BasedMap A.val V.val)
    (c : Spaces.basedCells V.val) (B : Spaces.pairs V.val c)
    (hi : IsEmbedding i.hom)
    (e : letI := c.val; range i.hom = B.val.carrier)
    (d : Spaces.basedCells U.val) (f : BasedMap A.val U.val) :
    letI := c.val
    letI := d.val
    ∃ (b : C(B.val,U.val)) (l : BasedMap A.val U.val),
      Adjunction.CellularOn b ∧ b ⟨_,B.property⟩ = U.val.point ∧
      (∀ x, b ⟨i x,by rw [← e]; exact mem_range_self x⟩ = l x) ∧
      CofiberSpec.cls l = CofiberSpec.cls f := by
  let := c.val
  let := d.val
  obtain ⟨dc,sk⟩ := partCells V c B
  let Y := part V c B
  let : CWStructure Y := dc.val
  let L : CW := ⟨Y,⟨C1_6.cwGenerated Y,weakHausdorff_of_t2⟩,⟨dc⟩⟩
  let k := inc V c B
  have hk : range k.hom = B.val.carrier := Subtype.range_coe
  obtain ⟨s,hs⟩ := factorBased i hi k (by rw [e,hk])
  obtain ⟨t,ht⟩ := factorBased k IsEmbedding.subtypeVal i (by rw [e,hk])
  have st (x) : s (t x) = x := hi.injective
    ((congrArg (fun z => z.hom (t x)) hs).trans (congrArg (fun z => z.hom x) ht))
  obtain ⟨b,hb,eq⟩ := basedCellular L U dc d (f.comp s)
  refine ⟨b.hom,b.comp t,fun n x hx => hb n (sk n x hx),b.point_eq,?_,?_⟩
  · intro x
    exact congrArg b.hom (Subtype.ext (congrArg (fun z => z.hom x) ht.symm))
  · have e' : (f.comp s).comp t = f := BasedMap.ext fun x => congrArg f.hom (st x)
    exact (congrArg (CofiberSpec.pull t U.val) eq).trans (congrArg CofiberSpec.cls e')

open Adjunction in
theorem attachCylinder : cylinderConstruction.{u} := by
  intro X U d hu f g
  obtain ⟨M⟩ := intervalExists X
  obtain ⟨hi,c,B,e⟩ := M.sub
  let := c.val
  let := d.val
  obtain ⟨b,l,hb,hp,he,hl⟩ :=
    approximateAttachment (ends X) M.V U M.i c B hi e d (fork f g)
  let W := Adjunction.Space b
  let w := base b U.val.point
  let : CWStructure W := Adjunction.cw b hb
  obtain ⟨hcont,hs⟩ := preserves b hb
  obtain ⟨a₀,z,hz⟩ := d.property
  obtain ⟨a',ha⟩ := HCWCylinder.charts (i := base b) ⟨hcont,hs⟩ 0 a₀
  let hc : Spaces.basedCells (based W w) :=
    ⟨Adjunction.cw b hb,a',z,(ha _).trans (congrArg (base b) hz)⟩
  let P : CW := ⟨based W w,⟨C1_6.cwGenerated W,weakHausdorff_of_t2 (A := W)⟩,⟨hc⟩⟩
  let k : BasedMap U.val P.val := ⟨⟨base b,hcont⟩,rfl⟩
  let a : B.val := ⟨_,B.property⟩
  let r : BasedMap M.V.val P.val :=
    ⟨⟨send b,cont b⟩,(onB b a).trans (congrArg (base b) hp)⟩
  have sq : r.comp M.i = k.comp l := by
    apply BasedMap.ext
    intro x
    exact (onB b ⟨M.i x,by rw [← e]; exact mem_range_self x⟩).trans
      (congrArg (base b) (he x))
  have hk : extendsCells (Z := U) (Y := P) d
      hc k := hs
  refine ⟨P,k,_,?_,hk,?_⟩
  · apply Adjunction.connected b hu
    intro y
    obtain ⟨x,hx⟩ := M.touch y
    exact ⟨⟨M.i x,by rw [← e]; exact mem_range_self x⟩,hx⟩
  let Q₀ := based (HCWQuotient.Collapse B.val.carrier) (HCWQuotient.proj B.val.carrier a.val)
  let Q : CW := ⟨Q₀,quotientCW B.val a Q₀ _ (HCWQuotient.presents B.val.carrier) rfl⟩
  let p : BasedMap M.V.val Q.val := ⟨⟨HCWQuotient.proj B.val.carrier,
    (HCWQuotient.presents _).1.continuous⟩,rfl⟩
  let q : BasedMap P.val Q.val :=
    ⟨⟨collapseTo b a,(collapseModel b a).1.continuous⟩,rfl⟩
  have pres : HCWQuotient.Presents (range M.i.hom) p.hom := by
    rw [e]
    exact HCWQuotient.presents _
  obtain ⟨D,hD,hd⟩ := coneOfEmbedding M.i M.sub p pres
  obtain ⟨F,hF,ht⟩ := coneOfEmbedding k hk.sub q (collapseModel b a)
  have start : CofiberSpec.cls (l.comp (face X false)) = CofiberSpec.cls f :=
    congrArg (CofiberSpec.pull (face X false) U.val) hl
  have finish : CofiberSpec.cls (l.comp (face X true)) = CofiberSpec.cls g :=
    congrArg (CofiberSpec.pull (face X true) U.val) hl
  refine ⟨M.V,M.i,M.proj,M.left,M.right,M.hom,l,start,finish,r,sq,Q,D,F,?_⟩
  apply BasedMap.ext
  refine Cofiber.coneInd M.i ?_ ?_
  · intro y
    exact (congrArg (fun t => t.hom (r y)) hF).trans
      ((collapseSend b a y).trans (congrArg (fun t => t.hom y) hD.symm))
  · intro t y
    exact (ht t (l y)).trans (hd t y).symm

theorem enlargement : BrownSpec.enlargement.{u} := reduction attachCylinder

end IndexGeometry.TOP05.Brown
