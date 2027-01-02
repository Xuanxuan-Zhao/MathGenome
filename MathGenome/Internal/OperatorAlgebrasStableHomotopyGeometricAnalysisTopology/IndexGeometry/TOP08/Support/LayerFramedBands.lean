import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LayerPosition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerFramedBands
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TestSphere
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LayerLiftedRows
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Bands
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LayerArcTube
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LayerCapComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LayerSweepExtension

noncomputable section
namespace IndexGeometry.TOP08.LayerFramedBands
open JointTopology HandleData MorseData SideMorse TestSphere LayerRows LayerPosition Set
open JointTopology.Surgery.SDeckAction.Spec
open CategoryTheory DiskCopies P202Specs.RelativeSingularChains P202Specs.LocalOrientation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {d q r : ℕ} {R : Region.{0} d} {J : Height R}
  {W U : Window J q (r+1)} {F : Sheet R (r+2) q}
  {E : Type} [TopologicalSpace E] {p : E → R.W.X}

/-- Parametrized core with an actual Euclidean chart after the batch.
No framing on the incoming side needs to be fixed during the slides. -/
def Charted (U : Window J q (r+1)) (T : Sheet R (q+1) (r+1)) : Prop :=
  ∃ φ : HandleData.V (q+1) × HandleData.V r → level J.h U.c,
    openProduct (ambient id) (plotsOn R _) φ ∧
    Through U.upper (axis T) (fun s => (φ (s.val,0)).val)

lemma missesAxes (h : Thinned W U) {T : Sheet R (q+1) (r+1)} (c : Charted U T) :
    Disjoint (range (axis T)) (Axes W) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,e,he⟩ := h
  obtain ⟨φ,_,hc⟩ := c
  refine disjoint_left.mpr ?_
  rintro _ ⟨s,rfl⟩ hm
  obtain ⟨G,hG,t,ht⟩ := mem_iUnion₂.mp hm
  let f : W.nextFeet := ⟨G,hG⟩
  apply (footOutside U.high _ (e f).property (t,Crossing.disk 0)).2
  change ∃ y, U.upper (axis (e f).val t) y
  rw [(he f).1]
  exact ⟨_,ht.symm ▸ hc s⟩

lemma framedOfChart (chosen : F ∈ W.faces) (h : Thinned W U)
    (lo : U.lower = W.lower) {T : Sheet R (q+1) (r+1)} (c : Charted U T) :
    ∃ S : Spanning W F, S.U = U ∧ axis S.early = axis T := by
  have apart := missesAxes h c
  obtain ⟨φ,op,tr⟩ := c
  let := R.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere (r+1)) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk (q+1)) := Surgery.Radial.ballCompact
  let K := ⋃ G ∈ U.nextFaces, range G
  have closed : IsClosed K := (Longitude.finiteWalls U.high).2.isClosed_biUnion
    fun G hg => (isCompact_range ((layerMarkings U.high).2 G hg).1.continuous).isClosed
  have safe (s : HandleData.Sphere (q+1)) : (φ (s.val,0)).val ∉ K := by
    intro m
    obtain ⟨G,hg,v,eq⟩ := mem_iUnion₂.mp m
    apply (freeOutside U.high G hg v).2
    rw [eq]
    exact ⟨_,tr s⟩
  obtain ⟨B,mb,std,base,off⟩ := DiskFrame.thinDisk op closed safe
  have pre (v) : ∃ x, U.upper x (B v) := by
    rcases freeCover U.high _ (mb.2.1 (mem_range_self v)) with h|⟨G,hg,m⟩
    · exact h
    exact (off v (mem_iUnion₂.mpr ⟨G,hg,m⟩)).elim
  choose A ha using pre
  have eq : axis A = axis T := by
    funext s
    apply (layerUnique U.high).2 _ _ (axis B s) (ha (s,Crossing.disk 0))
    rw [base]
    exact tr s
  have ch : F ∈ U.faces := h.2.2.2.2.2.1.symm ▸ chosen
  exact ⟨⟨U,h,lo,A,B,(throughMarked U.high ha).mpr mb,ha,mb,ch,std,eq.symm ▸ apart⟩,rfl,eq⟩

open BandSpec
open IndexGeometry.TOP08.Surgery (Datum S core)

def sphereChange (q : ℕ) : spherePair q ≅ SpherePair q where
  hom := ⟨TopCat.ofHom ⟨fun x => ⟨x.val,mem_sphere_zero_iff_norm.mp x.property⟩,
    continuous_subtype_val.subtype_mk _⟩, fun _ h => False.elim h⟩
  inv := ⟨TopCat.ofHom ⟨fun x => ⟨x.val,mem_sphere_zero_iff_norm.mpr x.property⟩,
    continuous_subtype_val.subtype_mk _⟩, fun _ h => False.elim h⟩
  hom_inv_id := by rfl
  inv_hom_id := by rfl

lemma signOfGenerators {M : Type*} [AddCommGroup M] [mod : Module ℤ M]
    {z w : M} (hz : IsGenerator ℤ z) (hw : IsGenerator ℤ w) :
    ∃ ε : ℤˣ, ε.val • z = w := by
  have em : mod = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  subst mod
  obtain ⟨a,ha⟩ := hz.2 w
  obtain ⟨b,hb⟩ := hw.2 z
  change a • z = w at ha
  change b • w = z at hb
  have e : b*a = 1 := hz.1 (by
    change (b*a) • z = (1 : ℤ) • z
    rw [mul_smul,ha,hb,one_smul])
  exact ⟨⟨a,b,(mul_comm _ _).trans e,e⟩,ha⟩

variable {D : Model J W.b}

def Represents (D : Model J W.b) (A : Datum D.M q r) (T : Sheet R (q+1) (r+1)) :=
  ∀ v : S q, D.inc (core A v) = axis T ((sphereChange q).hom.map v)

def Realizes (p : E → R.W.X) (W : Window J q (r+1)) (D : Model J W.b)
    (A : Datum D.M q r) (x : Classes p W) : Prop :=
  ∃ (a : spherePair q ⟶ LevelPair p W) (z : H (spherePair q) q),
    IsGenerator ℤ z ∧ (∀ v : S q, p (a.map v).val = D.inc (core A v)) ∧ pushH q a z = x

lemma realizes_iff {T : Sheet R (q+1) (r+1)} {A : Datum D.M q r}
    (m : Represents (W := W) D A T) (x : Classes p W) :
    Realizes p W D A x ↔ AxisClass p W T x := by
  constructor
  · rintro ⟨a,z,hz,ha,rfl⟩
    refine ⟨(sphereChange q).inv ≫ a,pushH q (sphereChange q).hom z,
      DiskCopies.pullGenerator
        ((relativeHomologyFunctor ℤ ℤ q).mapIso (sphereChange q)).toLinearEquiv.symm z hz,
      fun v => (ha ((sphereChange q).inv.map v)).trans (m _),?_⟩
    rw [Incidence.pushTwice,Iso.hom_inv_id_assoc]
  · rintro ⟨a,z,hz,ha,rfl⟩
    refine ⟨(sphereChange q).hom ≫ a,pushH q (sphereChange q).inv z,
      DiskCopies.pullGenerator
        ((relativeHomologyFunctor ℤ ℤ q).mapIso (sphereChange q)).toLinearEquiv z hz,
      fun v => (ha _).trans (m v).symm,?_⟩
    rw [Incidence.pushTwice,Iso.inv_hom_id_assoc]

/-- A path in the full lift specifies the required copy directly, so the
deck element in Addition can be the identity, even for repeated targets. -/
theorem addRealized (hp : regularCover p) (sc : SimplyConnectedSpace (p ⁻¹' Cut W))
    {A T : Datum D.M q r} {x y : Classes p W}
    (hx : Realizes p W D A x) (hy : Realizes p W D T y)
    (a₀ t₀ : S q) (P : Datum D.M q r → Prop)
    (slide : ∀ (γ : Path (core A a₀) (core T t₀)) (ε : ℤˣ),
      ∃ B, P B ∧ Addition ∅ A B T a₀ t₀ γ ε) :
    ∃ B, P B ∧ Realizes p W D B (x + y) := by
  obtain ⟨a,z,hz,ha,rfl⟩ := hx
  obtain ⟨t,w,hw,ht,rfl⟩ := hy
  obtain ⟨ε,rfl⟩ := signOfGenerators hz hw
  have eq : range D.inc = Cut W := D.image
  have : PathConnectedSpace (fullLift p (range D.inc)) := by
    rw [eq]
    exact (inferInstanceAs (PathConnectedSpace (p ⁻¹' Cut W)))
  obtain ⟨γ,l,hl⟩ := Bands.pathForLabel hp D.inc D.emb (ha a₀) (ht t₀) 1
  obtain ⟨B,hB,add⟩ := slide γ ε
  obtain ⟨b,hb,_,sum⟩ := add hp (Cut W) (Outside W) D.inc eq.subset
    (by simp) a t ha ht 1 l hl
  refine ⟨B,hB,b,z,hz,hb,?_⟩
  rw [sum]
  rcases Int.units_eq_one_or ε with rfl|rfl <;>
    simp [MonoidAlgebra.single_neg]

/-- Assemble a row using a family of admissible intermediate spheres.
The invariant may include geometric data needed for the next band. -/
theorem spanOfSlides (hp : regularCover p) (sc : SimplyConnectedSpace (p ⁻¹' Cut W))
    (chosen : F ∈ W.faces) (row : Row p W F)
    (thin : Thinned W U) (lo : U.lower = W.lower)
    (P : Datum D.M q r → Prop)
    (start : ∃ A, P A ∧ Realizes p W D A 0)
    (chart : ∀ A, P A → ∃ T, Represents (W := W) D A T ∧ Charted U T)
    (slide : ∀ A, P A → ∀ T ∈ W.nextFeet,
      ∃ (B : Datum D.M q r) (s t : S q), Represents (W := W) D B T ∧
      ∀ (γ : Path (core A s) (core B t)) (ε : ℤˣ),
        ∃ C, P C ∧ Addition ∅ A C B s t γ ε) :
    ∃ S : Spanning W F, ∃ x : Classes p W, AxisClass p W S.early x ∧ Meridian p W F x := by
  obtain ⟨l,terms,mer⟩ := row
  have build (L : List (Classes p W))
      (h : ∀ x ∈ L, ∃ T ∈ W.nextFeet, AxisClass p W T x) :
      ∃ A, P A ∧ Realizes p W D A L.sum := by
    induction L with
    | nil => exact start
    | cons x xs ih =>
      obtain ⟨A,hA,ha⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      obtain ⟨T,hT,hx⟩ := h x List.mem_cons_self
      obtain ⟨B,s,t,m,act⟩ := slide A hA T hT
      rw [List.sum_cons,add_comm x xs.sum]
      exact addRealized hp sc ha ((realizes_iff m x).mpr hx) s t P act
  obtain ⟨A,hA,ha⟩ := build l terms
  obtain ⟨T,m,c⟩ := chart A hA
  obtain ⟨S,_,eq⟩ := framedOfChart chosen thin lo c
  obtain ⟨a,z,hz,hf,e⟩ := (realizes_iff m _).mp ha
  refine ⟨S,_,⟨a,z,hz,?_,e⟩,mer⟩
  rw [eq]
  exact hf


open P202Specs.SpheresDisks
lemma sphereGenerator (hq : 1 ≤ q) :
    ∃ z : H (SpherePair q) q, IsGenerator ℤ z := by
  obtain ⟨e⟩ := (P202.SpheresDisks.diskHomology ℤ ℤ (q+1) (q+1)).1 rfl
  have gen : IsGenerator ℤ (e.symm 1) := by
    apply DiskCopies.pullGenerator e
    simp [IsGenerator]
    exact Function.bijective_id
  have g := LayerRows.Boundary.generator hq
    (P202.RelativeSingularChains.sequence_shortExact _ _) _ gen
  exact ⟨_,DiskCopies.pullGenerator
    ((relativeHomologyFunctor ℤ ℤ q).mapIso
      (LayerRows.Boundary.sphereIso q)).toLinearEquiv.symm _ g⟩

/-- A round sphere in an early exterior chart starts the induction at zero. -/
lemma initialClass (hq : 1 ≤ q) (hp : regularCover p)
    (T : Sheet R (q+1) (r+1)) (f : C(HandleData.V (q+1),R.W.X))
    (rim : ∀ s : HandleData.Sphere (q+1), f s.val = axis T s)
    (outside : ∀ s, axis T s ∈ Outside W) : AxisClass p W T 0 := by
  obtain ⟨e,he⟩ := hp.1.1 (f 0)
  obtain ⟨a,⟨_,ha⟩,_⟩ :=
    (P202.Topology.covering_to_library hp.1).existsUnique_continuousMap_lifts f 0 e he
  have proj (s : HandleData.Sphere (q+1)) : p (a s.val) = axis T s :=
    (congrFun ha s.val).trans (rim s)
  have mem (s : HandleData.Sphere (q+1)) : p (a s.val) ∈ Outside W :=
    (proj s).symm ▸ outside s
  let u : SpherePair q ⟶ LevelPair p W :=
    ⟨TopCat.ofHom ⟨fun s => ⟨a s.val,(mem s).1⟩,
      (a.continuous.comp continuous_subtype_val).subtype_mk _⟩,fun _ h => False.elim h⟩
  obtain ⟨z,hz⟩ := sphereGenerator hq
  have zero : pushH q u = 0 := by
    apply P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset
    exact mem
  exact ⟨u,z,hz,proj,by rw [zero]; rfl⟩

/-- Find room for the starting ball. An exterior point on an upper axis
can be pushed a little way in the normal disk of that very footprint. -/
lemma room (sc : SimplyConnectedSpace (p ⁻¹' Outside W)) :
    ∃ O : Set R.W.X, IsOpen O ∧ (O ∩ Cut W).Nonempty ∧ O ∩ Cut W ⊆ Outside W ∧
      Disjoint O (Axes W) := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere (r+2)) := Surgery.Radial.sphereCompact
  let : CompactSpace (HandleData.Sphere (q+1)) := Surgery.Radial.sphereCompact
  let B := ⋃ G ∈ W.faces, range (axis G)
  have cb : IsClosed B := (Longitude.finiteWalls W.low).2.isClosed_biUnion
    fun G h => (isCompact_range (axisContinuous ((layerMarkings W.low).2 G h))).isClosed
  have ca : IsClosed (Axes W) := (footFacts W.high).1.isClosed_biUnion
    fun T h => (isCompact_range (axisContinuous ((layerMarkings W.high).1 T h))).isClosed
  refine ⟨Bᶜ ∩ (Axes W)ᶜ,cb.isOpen_compl.inter ca.isOpen_compl,?_,
    fun _ h => ⟨h.2,h.1.1⟩,disjoint_left.mpr fun _ h => h.2⟩
  obtain ⟨x⟩ := (inferInstance : (Nonempty (p ⁻¹' Outside W)))
  have hx : p x.val ∈ Outside W := x.property
  by_cases h : p x.val ∈ Axes W
  · obtain ⟨T,ht,s,hs⟩ := mem_iUnion₂.mp h
    have mark := (layerMarkings W.high).1 T ht
    let u : unitInterval → Disk (r+1) := fun t =>
      ⟨ t.val • EuclideanSpace.single 0 (1 : ℝ),by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,t.property.2]⟩
    have cu : Continuous u := (continuous_subtype_val.smul continuous_const).subtype_mk _
    let f : unitInterval → R.W.X := fun t => T (s,u t)
    have cf : Continuous f := mark.1.continuous.comp (continuous_const.prodMk cu)
    have z : u 0 = Crossing.disk 0 := by
      apply Subtype.ext
      rw [Surgery.CrossingProof.disk_zero]
      simp [u]
    have m : (0 : unitInterval) ∈ f ⁻¹' Bᶜ := by
      change T (s,u 0) ∉ B
      rw [z]
      change axis T s ∉ B
      rw [hs]
      exact hx.2
    have ex : ∃ t ∈ f ⁻¹' Bᶜ, t ≠ 0 := by
      by_contra! bad
      have e : f ⁻¹' Bᶜ = {0} :=
        Subset.antisymm (fun t ht => bad t ht) (singleton_subset_iff.mpr m)
      have cl : IsClosed (f ⁻¹' Bᶜ) := by rw [e]; exact isClosed_singleton
      have all := IsClopen.eq_univ (s := f ⁻¹' Bᶜ) ⟨cl,cb.isOpen_compl.preimage cf⟩ ⟨0,m⟩
      exact (one_ne_zero : (1 : unitInterval) ≠ 0) (bad 1 (by rw [all]; trivial))
    obtain ⟨t,hm,ne⟩ := ex
    refine ⟨f t,⟨hm,?_⟩,mark.2.1 (mem_range_self _)⟩
    intro hit
    obtain ⟨G,hg,v,eq⟩ := mem_iUnion₂.mp hit
    have same := (footFacts W.high).2 G hg T ht _ _ eq
    subst G
    have a : Crossing.disk (0 : HandleData.V (r+1)) = u t :=
      congrArg Prod.snd (mark.1.injective eq)
    have b := congrArg (fun w : Disk (r+1) => w.val 0) a
    rw [Surgery.CrossingProof.disk_zero] at b
    apply ne
    exact Subtype.ext (by simpa [u] using b.symm)
  exact ⟨p x.val,⟨hx.2,h⟩,hx.1⟩

/-- Reserve a compact neighborhood before starting any slides. -/
lemma reserve (sc : SimplyConnectedSpace (p ⁻¹' Outside W)) (chosen : F ∈ W.faces) :
    ∃ (U : Window J q (r+1)) (K : Set R.W.X), Thinned W U ∧ U.lower = W.lower ∧
      IsCompact K ∧ (interior K ∩ Cut W).Nonempty ∧ K ∩ Cut W ⊆ Outside W ∧
      (∀ T ∈ U.nextFeet, ∀ v, T v ∉ K) ∧
      ∃ δ : Radius, ∀ z, z.1.2.val < δ.val → R.side z ∉ K := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let := SmoothManifolds.TopologicalManifold.locallyCompactSpace R.W.smooth.topologicalManifold
  obtain ⟨O,op,⟨x,hx,cx⟩,safe,off⟩ := room sc
  obtain ⟨K,ck,m,sub⟩ := exists_compact_subset op hx
  obtain ⟨U,h,lo,avoid⟩ := Shrink.thin W ⟨F,chosen⟩ ck.isClosed
    (fun T ht s hs => disjoint_left.mp off (sub hs) (mem_iUnion₂.mpr ⟨T,ht,s,rfl⟩))
  exact ⟨U,K,h,lo,ck,⟨x,m,cx⟩,fun _ z => safe ⟨sub z.1,z.2⟩,avoid,R.escape K ck⟩

open Filter Topology TestSpanningChart
open scoped ContDiff
open SmoothManifolds.ModelData

/-- The final lower handle gives a regular chart even if the upper batch
is empty and the cut is the outgoing boundary. -/
lemma cutPatch (chosen : F ∈ W.faces) (x : level J.h W.b) :
    BirthTransport.Centers.HasPatch (H := J) x := by
  have batch : Batch J q 0 W.b W.n W.lower := by
    rcases layerBatch W.low with ⟨h,_,_⟩ | L
    · rcases layerSize W.low with ⟨_,_,he⟩ | ⟨hn,_⟩
      · exact (Set.notMem_empty _ (he ▸ chosen)).elim
      exact (hn.ne' h).elim
    exact L
  obtain ⟨a,j,⟨P⟩⟩ := Shrink.endPiece batch
  have eq : level J.reverse.h (1-W.b) = level J.h W.b := by
    ext z
    change 1 - J.h z = 1 - W.b ↔ J.h z = W.b
    simp
  let i := Homeomorph.setCongr eq
  obtain ⟨O,f,op,h,e,hf⟩ := BirthTransport.Centers.patches P.reverse (i.symm x)
  refine ⟨O,i ∘ f,op,h,by rw [Function.comp_apply,e,i.apply_symm_apply],
    i.isOpenEmbedding.comp hf.1,?_⟩
  exact fun z n s u t m => hf.2 z n s u t m

/-- Compress all Euclidean coordinates into the prescribed neighborhood.
The inverse only needs to be smooth on the image. -/
lemma smallChart (chosen : F ∈ W.faces) (dim : q+(r+2) = d+1)
    {K : Set R.W.X} (m : (interior K ∩ Cut W).Nonempty) :
    ∃ φ : V (q+1) × V r → level J.h W.b,
      openProduct (ambient id) (plotsOn R _) φ ∧ ∀ v, (φ v).val ∈ K := by
  obtain ⟨x,hx,cx⟩ := m
  obtain ⟨O,f,op,h,e,hf⟩ := cutPatch chosen ⟨x,cx⟩
  let L : V d ≃L[ℝ] Euclidean d := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let P : (V (q+1) × V r) ≃L[ℝ] Euclidean d :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [V,Euclidean,Module.finrank_prod]; omega)
  let G := fun z : O => (f z).val
  let a : O := ⟨0,h⟩
  let H := G ⁻¹' interior K
  have ha : a ∈ H := by change (f ⟨0,h⟩).val ∈ interior K; rw [e]; exact hx
  have oh : IsOpen H := isOpen_interior.preimage
    (continuous_subtype_val.comp hf.1.continuous)
  let j : O → Euclidean d := L ∘ Subtype.val
  have oj : IsOpenEmbedding j := L.toHomeomorph.isOpenEmbedding.comp op.isOpenEmbedding_subtypeVal
  obtain ⟨B,ob,_,inside,db,C,cb,dc⟩ := boxChart (j a)
    ((oj.isOpenMap H oh).mem_nhds (mem_image_of_mem j ha))
  choose g hg eg using inside
  let u := g ∘ P
  have eu : j ∘ u = B ∘ P := funext fun z => eg (P z)
  have ou : IsOpenEmbedding u := oj.of_comp u (eu.symm ▸ ob.comp P.toHomeomorph.isOpenEmbedding)
  refine ⟨f ∘ u,⟨hf.1.comp ou,?_⟩,fun v => interior_subset (hg (P v))⟩
  intro z n s p t _
  refine Iff.trans ?_ (hf.2 _ n s (u ∘ p) t rfl)
  have coord : Subtype.val ∘ u = L.symm ∘ B ∘ P := by
    funext v
    exact (L.symm_apply_apply _).symm.trans (congrArg L.symm (eg (P v)))
  constructor
  · intro hp
    have b := mapAmbient hp (L.symm ∘ B ∘ P) (L.symm.contDiff.comp (db.comp P.contDiff))
    rw [← coord] at b
    exact b
  intro hp
  have b : ambient (B ∘ P) s p t := by
    rw [← eu]
    exact mapAmbient hp L L.contDiff
  have c := mapAmbientOn b C ob.isOpen_range (mem_range_self (P (p t))) dc
  have v := mapAmbient c P.symm P.symm.contDiff
  have inv : P.symm ∘ C ∘ B ∘ P = id := funext fun y =>
    (congrArg P.symm (cb (P y))).trans (P.symm_apply_apply _)
  rwa [inv] at v

/-- Carry the entire open chart, using the inverse graph on the open
complement of the free faces to prove openness of the transported image. -/
lemma carryChart {φ : V (q+1) × V r → level J.h U.b}
    (op : openProduct (ambient id) (plotsOn R _) φ)
    (off : ∀ v, ∀ T ∈ U.nextFeet, (φ v).val ∉ range T) :
    ∃ ψ : V (q+1) × V r → level J.h U.c,
      openProduct (ambient id) (plotsOn R _) ψ ∧
      ∀ v, U.upper (φ v).val (ψ v).val := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere (r+1)) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk (q+1)) := Surgery.Radial.ballCompact
  choose g hg using fun v => footCover U.high _ (φ v).property (off v)
  let ψ : V (q+1) × V r → level J.h U.c :=
    fun v => ⟨g v,(layerLevels U.high _ _ (hg v)).2⟩
  have emb : Embedded J U.c (ambient id) g :=
    (throughEmbedded (ambient id) U.high (f := Subtype.val ∘ φ) hg).mp
      ⟨IsEmbedding.subtypeVal.comp op.1.isEmbedding,by rintro _ ⟨v,rfl⟩; exact (φ v).property,op.2⟩
  refine ⟨ψ,⟨⟨IsEmbedding.subtypeVal.of_comp_iff.mp emb.1,?_⟩,emb.2.2⟩,hg⟩
  let K := ⋃ G ∈ U.nextFaces, range G
  have ck : IsClosed K := (Longitude.finiteWalls U.high).2.isClosed_biUnion
    fun G h => (isCompact_range ((layerMarkings U.high).2 G h).1.continuous).isClosed
  let O := (Subtype.val : level J.h U.c → R.W.X) ⁻¹' Kᶜ
  have oo : IsOpen O := ck.isOpen_compl.preimage continuous_subtype_val
  have pre (y : O) : ∃ x, U.upper x y.val.val := by
    apply (freeCover U.high _ y.val.property).resolve_right
    exact fun ⟨G,h,m⟩ => y.property (mem_iUnion₂.mpr ⟨G,h,m⟩)
  choose f hf using pre
  let i : O → R.W.X := fun y => y.val.val
  let P : Plots O := fun s p x => charts R.W.smooth s (i ∘ p) x
  have ei : Embedded J U.c P i :=
    ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,by
      rintro _ ⟨y,rfl⟩; exact y.val.property,fun _ _ _ _ _ _ => Iff.rfl⟩
  have ef := (throughEmbedded P U.high (f := f) (y := i) hf).mpr ei
  let b : O → level J.h U.b := fun y => ⟨f y,ef.2.1 (mem_range_self _)⟩
  have cb : Continuous b := ef.1.continuous.subtype_mk _
  have eq : range ψ = Subtype.val '' (b ⁻¹' range φ) := by
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      have m : ψ v ∈ O := by
        intro h
        obtain ⟨G,hG,z,hz⟩ := mem_iUnion₂.mp h
        exact (freeOutside U.high _ hG z).2 ⟨_,by rw [hz]; exact hg v⟩
      exact ⟨⟨_,m⟩,⟨v,Subtype.ext ((layerUnique U.high).2 _ _ _ (hg v) (hf ⟨_,m⟩))⟩,rfl⟩
    rintro ⟨w,⟨v,hv⟩,rfl⟩
    have e : (φ v).val = f w := congrArg Subtype.val hv
    exact ⟨v,Subtype.ext ((layerUnique U.high).1 _ _ _ (hg v) (e.symm ▸ hf w))⟩
  rw [eq]
  exact oo.isOpenEmbedding_subtypeVal.isOpenMap _ (op.1.isOpen_range.preimage cb)


/-- Start in a ball which avoids all belts and all upper footprints.
The chart itself, including the disk it contains, survives the batch. -/
theorem seed (hq : 2 ≤ q) (dim : q+(r+2) = d+1) (chosen : F ∈ W.faces)
    (hp : regularCover p) (sc : SimplyConnectedSpace (p ⁻¹' Outside W)) :
    ∃ S : Spanning W F, AxisClass p W S.early 0 ∧ Standard J S.U.b S.early
      ∧ (∀ v, S.early v ∈ Outside W) := by
  obtain ⟨U,K,h,lo,_,m,safe,off,_⟩ := reserve sc chosen
  have ch : F ∈ U.faces := h.2.2.2.2.2.1.symm ▸ chosen
  have cut : Cut U = Cut W := cut_eq U W h.2.2.2.2.2.2.2.1
  rw [← cut] at m safe
  obtain ⟨φ,op,hφ⟩ := smallChart ch dim m
  have away (v) (G) (hG : G ∈ U.nextFeet) : (φ v).val ∉ range G := by
    rintro ⟨w,e⟩
    exact off _ hG w (e.symm ▸ hφ v)
  obtain ⟨ψ,hψ,move⟩ := carryChart op away
  let L : BirthTransport.Frame r := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod,add_comm])
  obtain ⟨ε,he,small⟩ := BirthTransport.safeSmall L
  obtain ⟨t,ht,lt⟩ := exists_between he
  let M := (BirthTransport.scale _ ht).trans L
  let T := BirthTransport.roundWall φ M 1
  let B := BirthTransport.roundWall ψ M 1
  have mt : Marked J U.b T :=
    DiskFrame.markedOfExtension (BirthTransport.Round.tube M (small t ht lt) φ op)
  have hb : Through U.upper T B := fun v => move _
  have mb := (throughMarked U.high hb).mp mt
  have all (v) : T v ∈ Outside W := safe ⟨hφ _,mt.2.1 (mem_range_self _)⟩
  have et (s) : axis T s = (φ (s.val,0)).val := by
    simp [axis,T,BirthTransport.roundWall,Crossing.disk]
  have std {b : ℝ} (u : BirthTransport.DiskChart J b q r)
      (o : openProduct (ambient id) (plotsOn R _) u) :
      Standard J b (BirthTransport.roundWall u M 1) := by
    refine ⟨u,M,o,?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : V (r+1)) zero_lt_one] with v hv
    intro s
    simp [BirthTransport.roundWall,Crossing.disk,(mem_ball_zero_iff.mp hv).le]
  have sb := std ψ hψ
  have st := std φ op
  have c : Charted U T := ⟨ψ,hψ,fun s => by rw [et]; exact move _⟩
  refine ⟨⟨U,h,lo,T,B,mt,hb,mb,ch,sb,missesAxes h c⟩,?_,st,all⟩
  exact initialClass (by omega) hp T
    ⟨fun v => (φ (v,0)).val,continuous_subtype_val.comp
      (op.1.continuous.comp (continuous_id.prodMk continuous_const))⟩
    (fun s => (et s).symm) (fun s => all _)

namespace SheetData
open Rounding Atlas
open IndexGeometry.TOP08.Surgery (model cut)
open scoped Manifold

/-- Read the wall plot tests in an ordinary centered chart of the product
of the metric sphere and its normal vector space. -/
lemma regular {M : GEO12.Manifold} {u : domain q r → M} (a : domain q r)
    (dim : q+(r+1) = M.dim)
    (ct : ∀ᶠ z in 𝓝 a, ContinuousAt u z)
    (inj : ∃ K ∈ 𝓝 a, InjOn u K)
    (test : ∀ {n} (s : Set (Euclidean n)) (g : s → domain q r) (x : s),
      g x = a → ContinuousAt g x →
      (Plot (inc ∘ g) x ↔ charts M.presentation s (u ∘ g) x)) :
    ContMDiffAt (model q r) M.model ∞ u a ∧
    Function.Bijective (mfderiv (model q r) M.model u a) := by
  let c := extChartAt (model q r) a
  let l : coords q r → coords q r := fun v => v + c a
  let k : coords q r → coords q r := fun v => v - c a
  have dl : ContDiff ℝ ∞ l := contDiff_id.add contDiff_const
  have dk : ContDiff ℝ ∞ k := contDiff_id.sub contDiff_const
  let j := c.symm ∘ l
  have ja : j 0 = a := by simp only [j,l,Function.comp_apply,zero_add]; exact extChartAt_to_inv a
  have tgt : ∀ᶠ v in 𝓝 (0 : coords q r), l v ∈ c.target := by
    apply dl.continuous.continuousAt.preimage_mem_nhds
    simp only [l,zero_add]
    exact extChartAt_target_mem_nhds _
  have dj : ∀ᶠ v in 𝓝 (0 : coords q r),
      ContMDiffAt 𝓘(ℝ,coords q r) (model q r) ∞ j v := by
    filter_upwards [tgt] with v hv
    exact ((contMDiffOn_extChartAt_symm (I := model q r) a).contMDiffAt
      (extChartAt_target_mem_nhds' hv)).comp v dl.contMDiff.contMDiffAt
  have tj : Tendsto j (𝓝 0) (𝓝 a) := ja ▸ dj.self_of_nhds.continuousAt.tendsto
  have left : ∀ᶠ v in 𝓝 (0 : coords q r), k (c (j v)) = v := by
    filter_upwards [tgt] with v hv
    simp only [j,Function.comp_apply,c.right_inv hv,k,l,add_sub_cancel_right]
  have loc : Local M (u ∘ j) := by
    constructor
    · filter_upwards [dj,tj.eventually ct] with v hv hu using hu.comp hv.continuousAt
    · obtain ⟨K,hK,h⟩ := inj
      refine ⟨_,inter_mem left (tj hK),?_⟩
      intro v hv w hw eq
      exact Eq.trans (Eq.symm hv.1) ((congrArg (k ∘ c) (h hv.2 hw.2 eq)).trans hw.1)
    intro n s p x z cp
    have tp : Tendsto p (𝓝 x) (𝓝 0) := z ▸ cp.tendsto
    have a0 : (j ∘ p) x = a := by rw [Function.comp_apply,z,ja]
    have cj : ContinuousAt (j ∘ p) x := by
      exact (show ContinuousAt j (p x) by rw [z]; exact dj.self_of_nhds.continuousAt).comp cp
    refine Iff.trans ?_ (test s _ x a0 cj)
    constructor
    · intro h
      refine plot_comp_near (g := p) h (H := inc ∘ j) ?_ EventuallyEq.rfl
      rw [z]
      filter_upwards [dj] with v hv using ((smooth_inc q r _).comp v hv).contDiffAt
    intro h
    let N := normalizeFirst (q := r) a.1
    have hn : N (inc a) = a := normalize_inc _ _
    have tn : Tendsto N (𝓝 (inc a)) (𝓝 a) :=
      by simpa only [N,normalize_inc] using (smooth_normalize a.1 (inc_ne a)).continuousAt.tendsto
    refine plot_comp_near h (H := k ∘ c ∘ N) ?_ ?_
    · rw [Function.comp_apply,z,ja]
      filter_upwards [continuous_fst.continuousAt.eventually_ne (inc_ne a),
        tn.eventually (extChartAt_source_mem_nhds (I := model q r) a)] with v hv hs
      rw [extChartAt_source] at hs
      exact (dk.contDiffAt.comp v
        ((contMDiffAt_extChartAt' (I := model q r) hs).comp v
          (smooth_normalize a.1 hv)).contDiffAt)
    filter_upwards [tp.eventually left] with y hy
    change k (c (normalizeFirst a.1 (inc (j (p y))))) = p y
    rw [normalize_inc]
    exact hy
  obtain ⟨sm,bij,_⟩ := loc.full (by simp [coords,Module.finrank_prod,V,dim])
  have e : (k ∘ c) a = 0 := sub_self _
  have dc : ContMDiffAt (model q r) 𝓘(ℝ,coords q r) ∞ (k ∘ c) a :=
    dk.contMDiff.contMDiffAt.comp a contMDiffAt_extChartAt
  have eq : u =ᶠ[𝓝 a] (u ∘ j) ∘ (k ∘ c) := by
    filter_upwards [extChartAt_source_mem_nhds (I := model q r) a] with v hv
    simp only [Function.comp_apply,j,l,k,sub_add_cancel,c.left_inv hv]
  have du : ContMDiffAt (model q r) M.model ∞ u a :=
    ((show ContMDiffAt 𝓘(ℝ,coords q r) M.model ∞ (u ∘ j) ((k ∘ c) a) by
      rw [e]; exact sm).comp a dc).congr_of_eventuallyEq eq
  have h : Function.Surjective (mfderiv (model q r) M.model u (j 0)) := by
    have d0 : ContMDiffAt (model q r) M.model ∞ u (j 0) := by rwa [ja]
    have sur := bij.2
    rw [mfderiv_comp _ (d0.mdifferentiableAt (by simp))
      (dj.self_of_nhds.mdifferentiableAt (by simp))] at sur
    exact fun y => by obtain ⟨v,hv⟩ := sur y; exact ⟨_,hv⟩
  rw [ja] at h
  exact ⟨du,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv (model q r) M.model u a).toLinearMap)
    (by change Module.finrank ℝ (coords q r) = Module.finrank ℝ (Euclidean M.dim)
        simp [coords,V,Euclidean,Module.finrank_prod,dim])).mpr h,h⟩

open JointTopology.Surgery.CrossingProof
open IndexGeometry.TOP08.Surgery (Foot)
def half (z : domain q r) : Wall (q+1) (r+1) :=
  ((sphereChange q).hom.map z.1,Crossing.disk ((2:ℝ)⁻¹ • z.2))

lemma readHalf {z : domain q r} (h : ‖z.2‖ < 2) :
    (half z).2.val = (2:ℝ)⁻¹ • z.2 := by
  have lt : ‖(2:ℝ)⁻¹ • z.2‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith
  simp [half,Crossing.disk,lt.le]

lemma halfInj : InjOn (@half q r) {z | ‖z.2‖ < 2} := by
  intro z hz w hw eq
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun p => p.1.val) eq)
  have e := congrArg (fun p => p.2.val) eq
  change (half z).2.val = (half w).2.val at e
  rw [readHalf hz,readHalf hw] at e
  simpa only [smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)] using congrArg (fun v => (2:ℝ) • v) e

lemma halfContinuous {z : domain q r} (h : ‖z.2‖ < 2) : ContinuousAt half z := by
  let v : domain q r → HandleData.Sphere (q+1) := fun w =>
    ⟨w.1.val,mem_sphere_zero_iff_norm.mp w.1.property⟩
  have cv : Continuous v := (continuous_subtype_val.comp continuous_fst).subtype_mk _
  let t : domain q r → V (r+1) := fun w => (2:ℝ)⁻¹ • w.2
  have ct : Continuous t := by unfold t; fun_prop
  have m : ‖t z‖ < 1 := by
    unfold t
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith
  change ContinuousAt (fun w => (v w,Crossing.disk (t w))) z
  exact cv.continuousAt.prodMk ((LayerPosition.diskCont m).comp ct.continuousAt)

lemma halfTest {n} (s : Set (Euclidean n)) (g : s → domain q r) (x : s)
    (m : ‖(g x).2‖ < 2) (cg : ContinuousAt g x) :
    Plot (inc ∘ g) x ↔ wallPlots (q+1) (r+1) s (half ∘ g) x := by
  have e : (fun t => (half (g t)).2.val) =ᶠ[𝓝 x] (fun t => (2:ℝ)⁻¹ • (g t).2) :=
    (cg.snd.norm.eventually (gt_mem_nhds m)).mono fun _ h => readHalf h
  constructor
  · intro h
    have a : Germ x (fun t => ((g t).1.val,(g t).2)) := h
    exact a.fst.pair ((a.snd.map (fun v => (2:ℝ)⁻¹ • v) (by fun_prop)).replace e.symm)
  intro h
  have a : Germ x (fun t => ((g t).1.val,(half (g t)).2.val)) := h
  refine a.fst.pair (((a.snd.replace e).map (fun v => (2:ℝ) • v) (by fun_prop)).replace ?_)
  exact Eventually.of_forall fun t => smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0) _

/-- Restrict the disk variable by a factor of two. This leaves the whole
closed wall, including its rim, in a domain with two-sided plot tests. -/
theorem halfDatum (D : Model J W.b) (dim : q+(r+1) = d)
    {T : Sheet R (q+1) (r+1)} (h : Marked J W.b T) :
    ∃ A : Datum D.M q r, Represents (W := W) D A T ∧
      range (D.inc ∘ A.a) ⊆ range T ∧
      ∀ v, D.inc (A.a v) = T (half (v.1,v.2.val)) := by
  let u := LayerPosition.lift D h ∘ (@half q r)
  have eu : D.inc ∘ u = T ∘ half := funext fun _ => lift_eq h _
  let i : Foot q r → domain q r := Prod.map id Subtype.val
  let f := u ∘ i
  have bound (a : domain q r) (ha : a ∈ cut q r) : ‖a.2‖ < 2 :=
    lt_of_le_of_lt ha (by norm_num)
  have ct (a : domain q r) (ha : ‖a.2‖ < 2) : ContinuousAt u a :=
    (lift_emb D h).continuous.continuousAt.comp (halfContinuous ha)
  have inj : InjOn u {z | ‖z.2‖ < 2} :=
    fun _ hx _ hy e => halfInj hx hy ((lift_emb D h).injective e)
  have reg (z : domain q r) (hz : z ∈ cut q r) :
      ContMDiffAt (model q r) D.M.model ∞ u z ∧
        Function.Bijective (mfderiv (model q r) D.M.model u z) := by
    have m : {a : domain q r | ‖a.2‖ < 2} ∈ 𝓝 z :=
      continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (bound z hz))
    apply regular z (dim.trans D.dim.symm)
      ((eventually_mem_set.mpr m).mono ct) ⟨_,m,inj⟩
    intro n s g x eq cg
    refine Iff.trans ?_ (D.compare _ n s (u ∘ g) x rfl).symm
    change _ ↔ charts R.W.smooth s ((D.inc ∘ u) ∘ g) x
    rw [eu]
    exact (halfTest s g x (by rw [eq]; exact bound z hz) cg).trans
      (h.2.2 _ n s (half ∘ g) x rfl)
  have mem (v : Foot q r) : i v ∈ cut q r := v.2.property
  have ext : EqOn (Surgery.extend (M := D.M) f) u (cut q r) := by
    intro z hz
    simp only [Surgery.extend,dite_eq_left (show ‖z.2‖ ≤ 1 from hz)]
    rfl
  let : CompactSpace (Disk (r+1)) := Surgery.Radial.ballCompact
  have ci : IsEmbedding i := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have em : IsEmbedding f := by
    have cf : Continuous f := continuous_iff_continuousAt.mpr fun v =>
      (ct _ (bound _ (mem v))).comp ci.continuous.continuousAt
    exact (cf.isClosedEmbedding (fun x y eq => ci.injective
      (inj (bound _ (mem x)) (bound _ (mem y)) eq))).isEmbedding
  have interiorF : range f ⊆ D.M.model.interior D.M := by
    intro x _
    exact (D.M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
      (show x ∉ D.M.model.boundary D.M by rw [D.boundary]; simp)
  have smooth : ContMDiffOn (model q r) D.M.model ∞ (Surgery.extend (M := D.M) f) (cut q r) :=
    fun z hz => (reg z hz).1.contMDiffWithinAt.congr_of_eventuallyEq_of_mem
      (ext.eventuallyEq_nhdsWithin) hz
  have rank (z) (hz : z ∈ cut q r) :
      Function.Bijective (Surgery.differential (M := D.M) f z) := by
    have he : Surgery.extend (M := D.M) f =ᶠ[𝓝[cut q r] z] u := ext.eventuallyEq_nhdsWithin
    unfold Surgery.differential
    rw [he.mfderivWithin_eq_of_mem hz,mfderivWithin_eq_mfderiv (cut_unique q r z hz)
      ((reg z hz).1.mdifferentiableAt (by simp))]
    exact (tangentSpaceCast D.M.model _ _).bijective.comp (reg z hz).2
  refine ⟨⟨D.dim.trans dim.symm,f,interiorF,em,smooth,rank⟩,?_,?_,fun v => congrFun eu (i v)⟩
  · intro v
    change D.inc (u (i (v,Surgery.center r))) = _
    rw [show D.inc (u _) = T (half (i (v,Surgery.center r))) from congrFun eu _]
    simp [half,i,Surgery.center,axis]
  rintro _ ⟨v,rfl⟩
  exact ⟨_,(congrFun eu (i v)).symm⟩

theorem datum (D : Model J W.b) (dim : q+(r+1) = d)
    {T : Sheet R (q+1) (r+1)} (h : Marked J W.b T) :
    ∃ A : Datum D.M q r, Represents (W := W) D A T ∧
      range (D.inc ∘ A.a) ⊆ range T := by
  obtain ⟨A,rep,sub,_⟩ := halfDatum (W := W) D dim h
  exact ⟨A,rep,sub⟩

end SheetData
/-- The core of a standard sheet has the prescribed parametrization. -/
lemma Spanning.coreChart (Z : Spanning W F) : Charted Z.U Z.early := by
  obtain ⟨φ,L,o,h⟩ := Z.trivial
  refine ⟨φ,o,fun s => ?_⟩
  have e : axis Z.late s = (φ (s.val,0)).val := by
    simpa [axis] using h.self_of_nhds s
  change Z.U.upper _ (φ (s.val,0)).val
  rw [← e]
  exact Z.carried (s,Crossing.disk 0)

/-- An ambient sweep in the final level transports the whole chart.
The comparison is pointwise in the old parametrization. -/
lemma sweepChart (Z : Spanning W F) (I : Isotopy J Z.U.c)
    {T : Sheet R (q+1) (r+1)}
    (sweep : ∀ s, ∃ x : level J.h Z.U.c, x.val = axis Z.late s ∧
      Z.U.upper (axis T s) (I.move (x,1)).val) :
    Charted Z.U T := by
  obtain ⟨φ,L,o,h⟩ := Z.trivial
  obtain ⟨g,hg,eg⟩ := I.carries 1
  refine ⟨g ∘ φ,⟨g.isOpenEmbedding.comp o.1,?_⟩,?_⟩
  · intro z n s p x m
    exact (o.2 z n s p x m).trans (hg.1 _ n s (φ ∘ p) x rfl)
  intro s
  obtain ⟨x,hx,tx⟩ := sweep s
  have ex : x = φ (s.val,0) := Subtype.ext (hx.trans (by
    simpa [axis] using h.self_of_nhds s))
  change Z.U.upper _ (g (φ (s.val,0))).val
  rw [← ex,eg]
  exact tx

/-- One relative geometric move. Only the core must be swept on the late
level. No constraint is imposed on the later normal framing. -/
def RelativeMove (W : Window J q (r+1)) (F : Sheet R (r+2) q) (D : Model J W.b) :=
  ∀ (Z : Spanning W F) (T : Sheet R (q+1) (r+1)), T ∈ Z.U.nextFeet →
  ∀ (A B : Datum D.M q r), Represents (W := W) D A Z.early →
    range (D.inc ∘ A.a) ⊆ range Z.early →
    Represents (W := W) D B T → range (D.inc ∘ B.a) ⊆ range T →
    ∃ s t : S q, ∀ (γ : Path (core A s) (core B t)) (ε : ℤˣ),
    ∃ (C : Datum D.M q r) (Y : Sheet R (q+1) (r+1)),
      Represents (W := W) D C Y ∧ BandRoundingSpec.Comparison ∅ A C B s t γ ε ∧
      ∃ I : Isotopy J Z.U.c, Supported I ∅ ∧
        ∀ v, ∃ x : level J.h Z.U.c, x.val = axis Z.late v ∧
          Z.U.upper (axis Y v) (I.move (x,1)).val

theorem spanOfRelativeMove (dim : q+(r+2) = d+1) (hq : 2 ≤ q)
    (chosen : F ∈ W.faces) (D : Model J W.b)
    (hp : regularCover p) (sc : SimplyConnectedSpace (p ⁻¹' Cut W))
    (so : SimplyConnectedSpace (p ⁻¹' Outside W)) (row : Row p W F)
    (step : RelativeMove W F D) :
    ∃ Z : Spanning W F, ∃ x : Classes p W, AxisClass p W Z.early x ∧ Meridian p W F x := by
  obtain ⟨l,terms,mer⟩ := row
  suffices ∃ Z : Spanning W F, AxisClass p W Z.early l.sum from
    this.elim fun Z h => ⟨Z,_,h,mer⟩
  clear mer
  induction l with
  | nil =>
    obtain ⟨Z,hZ,_⟩ := seed hq dim chosen hp so
    exact ⟨Z,hZ⟩
  | cons x l ih =>
    obtain ⟨Z,hz⟩ := ih (fun y hy => terms y (List.mem_cons_of_mem _ hy))
    obtain ⟨T,hT,hx⟩ := terms x List.mem_cons_self
    obtain ⟨_,_,_,_,_,_,_,_,_,e,he⟩ := Z.thin
    let G := e ⟨T,hT⟩
    have eq : axis G.val = axis T := (he ⟨T,hT⟩).1
    have mz : Marked J W.b Z.early := Z.thin.1 ▸ Z.marked
    have mg : Marked J W.b G.val := Z.thin.1 ▸ (layerMarkings Z.U.high).1 _ G.property
    have d' : q+(r+1) = d := by omega
    obtain ⟨A,ha,sa⟩ := SheetData.datum (W := W) D d' mz
    obtain ⟨B,hb,sb⟩ := SheetData.datum (W := W) D d' mg
    have bt : Represents (W := W) D B T := by
      intro v
      rw [← eq]
      exact hb v
    obtain ⟨s,t,move⟩ := step Z G.val G.property A B ha sa hb sb
    let P : Datum D.M q r → Prop := fun C =>
      ∃ Y, Represents (W := W) D C Y ∧ Charted Z.U Y
    obtain ⟨C,⟨Y,m,c⟩,hc⟩ := addRealized hp sc ((realizes_iff ha _).mpr hz)
      ((realizes_iff bt _).mpr hx) s t P (by
        intro γ ε
        obtain ⟨C,Y,hY,comp,I,_,sweep⟩ := move γ ε
        exact ⟨C,⟨Y,hY,sweepChart Z I sweep⟩,Bands.addition_of_comparison (by omega) comp⟩)
    obtain ⟨Z',_,axisEq⟩ := framedOfChart chosen Z.thin Z.lower c
    obtain ⟨a,z,gen,lifted,sum⟩ := (realizes_iff m _).mp hc
    rw [List.sum_cons,add_comm x l.sum]
    exact ⟨Z',a,z,gen,by rw [axisEq]; exact lifted,sum⟩

open scoped InnerProductSpace
open BandMeridians BandPinchSpec

lemma signedIdentification (hq : 1 ≤ q) (u : S q) (ε : ℤˣ) :
    ∃ L : BandPinch.Orth q, L u.val = u.val ∧
      LinearMap.det L.toLinearEquiv.toLinearMap = -(ε.val : ℝ) := by
  rcases Int.units_eq_one_or ε with rfl|rfl
  · obtain ⟨v,hv⟩ := Bands.Pole.perp hq u
    change ⟪v.val,u.val⟫_ℝ = 0 at hv
    exact ⟨BandPinch.mirror v,by simp [BandPinch.mirrorEq,hv],by simp [BandPinch.detMirror]⟩
  refine ⟨LinearIsometryEquiv.refl ℝ _,rfl,?_⟩
  change LinearMap.det (LinearMap.id : Module.End ℝ (V (q+1))) = _
  simp

/-- Geometric endpoint in a disk patch with parameter u. The tube can
follow any representative of the requested path class. -/
def PatchMove (W : Window J q (r+1)) (F : Sheet R (r+2) q) (D : Model J W.b) :=
  ∀ (Z : Spanning W F) (T : Sheet R (q+1) (r+1)), T ∈ Z.U.nextFeet →
  ∀ (A B : Datum D.M q r), Represents (W := W) D A Z.early →
    range (D.inc ∘ A.a) ⊆ range Z.early →
    Represents (W := W) D B T → range (D.inc ∘ B.a) ⊆ range T →
    ∀ (X u : S q), ⟪u.val,X.val⟫_ℝ ∈ Ioo (-1:ℝ) 0 →
    ∀ L : BandPinch.Orth q, L u.val = u.val →
    ∀ δ : Path (core A u) (core B (opposite (opposite u))),
    ∃ (η : Path (core A u) (core B (opposite (opposite u)))) (h : ℝ)
        (f : C(S q,D.M)) (H : C(unitInterval × S q,D.M)),
      η.Homotopic δ ∧ 0 < h ∧ BandPinchSpec.Model A B u (opposite (opposite u)) L η h f ∧
      (∀ v, H (1,v) = f v) ∧ (∀ t, H (t,X) = core A X) ∧
      ∃ I : Isotopy J Z.U.c, Supported I ∅ ∧
        ∀ v : S q, ∃ x : level J.h Z.U.c, x.val = axis Z.late ((sphereChange q).hom.map v) ∧
          Z.U.upper (D.inc (H (0,v))) (I.move (x,1)).val

theorem relativeOfPatch (hq : 1 ≤ q) (hr : 1 ≤ r) (dim : q+(r+1) = d)
    (patch : PatchMove W F D) : RelativeMove W F D := by
  intro Z T hT A B ha sa hb sb
  let X : S q := ⟨EuclideanSpace.single 0 (1:ℝ),mem_sphere_zero_iff_norm.mpr (by simp)⟩
  obtain ⟨u,_,angle⟩ := selectPoint X (BandArcs.sphereJoined hq _ _).somePath ∅ finite_empty
  let Y := opposite u
  obtain ⟨α,src⟩ := segmentPath X u angle
  refine ⟨X,Y,?_⟩
  intro γ ε
  obtain ⟨L,lu,det⟩ := signedIdentification hq u ε
  have v : L u.val = (opposite Y).val := by simp [Y,opposite,lu]
  obtain ⟨β,tgt⟩ := semicircle X u Y angle L v
  let δ := (along A α).symm.trans (γ.trans (along B β).symm)
  obtain ⟨η,h,f,H,hom,pos,model,h1,fix,I,supp,sweep⟩ :=
    patch Z T hT A B ha sa hb sb X u angle L lu δ
  have based := BandArcs.corridorClass (along A α) (along B β) γ η hom
  let Y' : Sheet R (q+1) (r+1) := fun w => D.inc (H (0,(sphereChange q).inv.map w.1))
  have sw (s) : ∃ x : level J.h Z.U.c, x.val = axis Z.late s ∧
      Z.U.upper (axis Y' s) (I.move (x,1)).val := sweep ((sphereChange q).inv.map s)
  have chosen : F ∈ W.faces := Z.thin.2.2.2.2.2.1 ▸ Z.chosen
  obtain ⟨Z',_,e⟩ := framedOfChart chosen Z.thin Z.lower (sweepChart Z I sw)
  have mark : Marked J W.b Z'.early := Z'.thin.1 ▸ Z'.marked
  obtain ⟨C,hc,_⟩ := SheetData.datum (W := W) D dim mark
  have rep : Represents (W := W) D C Y' := by
    intro v
    rw [← e]
    exact hc v
  have h0 (v) : H (0,v) = core C v := D.emb.injective (rep v).symm
  have eq : core C X = core A X := (h0 X).symm.trans (fix 0)
  refine ⟨C,Y',rep,?_,I,supp,sw⟩
  exact (BandPinch.result hq hr A C B X Y u (opposite Y) L ε angle rfl v det α β src tgt
    η h pos f model H h0 h1 eq fix γ).1 ∅ (.deform .start based.symm)

/-- No fundamental group data are needed for the local patch. The
prescribed path already includes the required choice of lift. -/
theorem spanOfPatches
    (patch : ∀ {d q r : ℕ} {R : Region.{0} d} {J : Height R}
      (W : Window J q (r+1)) (F : Sheet R (r+2) q) (D : Model J W.b),
      6 ≤ d+1 → 2 ≤ q → 2 ≤ r → q+(r+2) = d+1 → PatchMove W F D) : spanType := by
  intro d q r R J W hd hq bound dim _ _ F chosen D _ E _ _ p hp sc so row
  apply spanOfRelativeMove dim hq chosen D hp sc so row
  exact relativeOfPatch (by omega) (by omega) (by omega)
    (patch W F D hd hq (by omega) dim)

namespace Corridor
open SideMorse.Simultaneous.Avoidance

/-- Move the path by the inverse of a radial compression. The entire
homotopy fixes the protected set, so its endpoints have constant tracks. -/
theorem pastWall {l t : ℝ} (band : SideMorse.Simultaneous.Avoidance.Band J l W.b t)
    (dim : q+(r+1) = d) (D : Model J W.b)
    {T : Sheet R (q+1) (r+1)} (mark : Marked J W.b T)
    {a b : D.M} (γ : Path a b)
    (miss : ∀ s, axis T s ∉ range (D.inc ∘ γ))
    (K : Set R.W.X) (ck : IsClosed K) (dis : Disjoint (range T) K)
    (ka : D.inc a ∈ K) (kb : D.inc b ∈ K) :
    ∃ η : Path a b, γ.Homotopic η ∧ EqOn η γ ((D.inc ∘ γ) ⁻¹' K) ∧
      (∀ x, D.inc (η x) ∉ range T) ∧ ∀ x, η x = γ x ∨ D.inc (η x) ∉ K := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere (q+1)) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk (r+1)) := Surgery.Radial.ballCompact
  let U := range (D.inc ∘ γ)
  have cl : IsClosed U := (isCompact_range (D.inc.continuous.comp γ.continuous)).isClosed
  have good (v : Wall (q+1) (r+1)) (hv : v ∈ T ⁻¹' U) : 0 < ‖v.2.val‖ := by
    apply norm_pos_iff.mpr
    intro h
    have e : v.2 = Crossing.disk 0 := Subtype.ext (by simp [Crossing.disk,h])
    exact miss v.1 (by unfold axis; rw [← e]; exact hv)
  obtain ⟨δ,hδ,lb⟩ := (cl.preimage mark.1.continuous).isCompact.exists_forall_le'
    (f := fun v => ‖v.2.val‖) (by fun_prop) good
  obtain ⟨C,out⟩ := extendWall band (by omega) mark.1 mark.2.1 mark.2.2 K ck dis
  obtain ⟨ρ,hρ,hr⟩ := exists_between C.large
  obtain ⟨G,_,fit⟩ := Shrink.radial hρ hδ (r+1)
  obtain ⟨M,off,eq⟩ := G.extend C hr
  let H : unitInterval × unitInterval → D.M := fun z =>
    D.equiv.symm (M.e.symm (D.equiv (γ z.2),z.1)).1
  have ch : Continuous H := D.equiv.symm.continuous.comp
    (M.e.symm.continuous.comp ((D.equiv.continuous.comp
      (γ.continuous.comp continuous_snd)).prodMk continuous_fst)).fst
  have back (s x : unitInterval) :
      M.e (D.equiv (H (s,x)),s) = (D.equiv (γ x),s) := by
    have time := M.inverse.time (D.equiv (γ x),s)
    change (M.e.symm (D.equiv (γ x),s)).2 = s at time
    unfold H
    rw [Homeomorph.apply_symm_apply]
    refine Eq.trans ?_ (M.e.apply_symm_apply (D.equiv (γ x),s))
    exact congrArg M.e (Prod.ext rfl time.symm)
  have fixed (y : D.M) (hy : D.inc y ∈ K) (s) :
      M.e (D.equiv y,s) = (D.equiv y,s) :=
    off _ (fun h => out _ h hy) s
  have keep (s x) (hx : D.inc (γ x) ∈ K) : H (s,x) = γ x :=
    D.equiv.injective (congrArg Prod.fst (M.e.injective
      ((back s x).trans (fixed _ hx s).symm)))
  have ends (s x) (hx : x ∈ ({0,1} : Set unitInterval)) : H (s,x) = γ x := by
    apply keep
    rcases hx with rfl | (rfl : x = 1)
    · rwa [γ.source]
    · rwa [γ.target]
  let η : Path a b := ⟨⟨fun x => H (1,x),ch.comp (continuous_const.prodMk continuous_id)⟩,
    (ends 1 0 (.inl rfl)).trans γ.source,(ends 1 1 (.inr rfl)).trans γ.target⟩
  refine ⟨η,⟨⟨⟨⟨H,ch⟩,fun x => ?_,fun _ => rfl⟩,ends⟩⟩,fun x hx => keep 1 x hx,?_,?_⟩
  · exact D.equiv.injective (congrArg Prod.fst (M.e.injective
      ((back 0 x).trans (M.start _).symm)))
  · rintro x ⟨p,hp⟩
    have wall : D.equiv (H (1,x)) = C.chart (includeWall C.large p) :=
      Subtype.ext (hp.symm.trans (C.onWall p).symm)
    have e := back 1 x
    rw [wall] at e
    obtain ⟨m,h⟩ := fit p.2.val p.2.property
    let v : Wall (q+1) (r+1) := (p.1,⟨_,m⟩)
    apply h.not_ge
    apply lb v
    refine ⟨x,?_⟩
    rw [← C.onWall]
    exact congrArg Subtype.val ((congrArg Prod.fst e.symm).trans
      (eq (includeWall C.large p,1)))
  · intro x
    apply or_iff_not_imp_left.mpr
    intro ne h
    exact ne (D.equiv.injective (congrArg Prod.fst
      ((fixed _ h 1).symm.trans (back 1 x))))


/-- Protect previously cleared walls while successively choosing the
angular coordinates in each remaining wall. -/
theorem exterior {l t : ℝ} (band : SideMorse.Simultaneous.Avoidance.Band J l W.b t)
    (dim : q+(r+1) = d) (hr : 1 ≤ r) (D : Model J W.b)
    {a b : D.M} (γ : Path a b) (K : Set R.W.X) (ck : IsClosed K)
    (ka : D.inc a ∈ K) (kb : D.inc b ∈ K)
    (A : Set (Sheet R (q+1) (r+1))) (fin : A.Finite)
    (marks : ∀ T ∈ A, Marked J W.b T)
    (sep : ∀ F ∈ A, ∀ G ∈ A, ∀ p q, F p = G q → F = G)
    (dis : ∀ T ∈ A, Disjoint (range T) K) :
    ∃ η : Path a b, γ.Homotopic η ∧ EqOn η γ ((D.inc ∘ γ) ⁻¹' K) ∧
      ∀ T ∈ A, ∀ x, D.inc (η x) ∉ range T := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere (q+1)) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk (r+1)) := Surgery.Radial.ballCompact
  induction A,fin using Set.Finite.induction_on with
  | empty => exact ⟨γ,.refl _,fun _ _ => rfl,by simp⟩
  | @insert T A ht fin ih =>
    have sub := subset_insert T A
    obtain ⟨ξ,hξ,eξ,mξ⟩ := ih (fun G hg => marks G (sub hg))
      (fun F hf G hg => sep F (sub hf) G (sub hg)) (fun G hg => dis G (sub hg))
    let L := K ∪ ⋃ G ∈ A, range G
    have cl : IsClosed L := ck.union (fin.isClosed_biUnion fun G hg =>
      (isCompact_range (marks G (sub hg)).1.continuous).isClosed)
    have dl : Disjoint (range T) L := by
      apply disjoint_left.mpr
      rintro _ ⟨p,rfl⟩ (h|h)
      · exact disjoint_left.mp (dis T (mem_insert _ _)) (mem_range_self p) h
      obtain ⟨G,hg,v,hv⟩ := mem_iUnion₂.mp h
      exact ht (sep G (sub hg) T (mem_insert _ _) v p hv ▸ hg)
    have mark := marks T (mem_insert _ _)
    obtain ⟨B,rep,inc⟩ := SheetData.datum (W := W) D dim mark
    have db : Disjoint (D.inc ⁻¹' L) (range B.a) := by
      apply disjoint_left.mpr
      rintro _ hx ⟨v,rfl⟩
      exact disjoint_left.mp dl (inc (mem_range_self v)) hx
    obtain ⟨ζ,hζ,eζ,mζ,oζ⟩ := Bands.avoidFoot B hr ξ (D.inc ⁻¹' L)
      (cl.preimage D.inc.continuous) db (.inl ka) (.inl kb)
    have miss (s) : axis T s ∉ range (D.inc ∘ ζ) := by
      rintro ⟨x,hx⟩
      have he := D.emb.injective ((rep ((sphereChange q).inv.map s)).trans hx.symm)
      exact mζ x ⟨_,he⟩
    obtain ⟨η,hη,eη,mη,oη⟩ := pastWall (W := W) band dim D mark ζ miss L cl dl
      (.inl ka) (.inl kb)
    refine ⟨η,(hξ.trans hζ).trans hη,?_,?_⟩
    · intro x hx
      have eq := eξ hx
      have ex : D.inc (ξ x) ∈ L := .inl (eq.symm ▸ (show D.inc (γ x) ∈ K from hx))
      have ez := eζ (show x ∈ ξ ⁻¹' (D.inc ⁻¹' L) from ex)
      exact (eη (show D.inc (ζ x) ∈ L by rwa [ez])).trans (ez.trans eq)
    · rintro G (rfl|hg) x
      · exact mη x
      intro h
      have hit : D.inc (η x) ∈ L := .inr (mem_iUnion₂.mpr ⟨G,hg,h⟩)
      have e := (oη x).resolve_right (not_not.mpr hit)
      rw [e] at hit h
      rw [(oζ x).resolve_right (not_not.mpr hit)] at h
      exact mξ G hg x h

/-- Both batches are nonempty during a slide. Their adjacent pieces
supply the regular collar required to extend the closed walls. -/
theorem inBatch (Z : Spanning W F) (target : Z.U.nextFeet.Nonempty)
    (dim : q+(r+1) = d) (hr : 1 ≤ r) (D : Model J W.b)
    {a b : D.M} (γ : Path a b) (K : Set R.W.X) (ck : IsClosed K)
    (ka : D.inc a ∈ K) (kb : D.inc b ∈ K)
    (dis : ∀ T ∈ Z.U.nextFeet, Disjoint (range T) K) :
    ∃ η : Path a b, γ.Homotopic η ∧ EqOn η γ ((D.inc ∘ γ) ⁻¹' K) ∧
      ∀ T ∈ Z.U.nextFeet, ∀ x, D.inc (η x) ∉ range T := by
  have pn := ((layerSize Z.U.low).resolve_left
    (fun e => Set.notMem_empty _ (e.2.2 ▸ Z.chosen))).1
  have pm := ((layerSize Z.U.high).resolve_left (fun e => target.ne_empty e.2.1)).1
  have low := (layerBatch Z.U.low).resolve_left (fun e => pn.ne' e.1)
  have high := (layerBatch Z.U.high).resolve_left (fun e => pm.ne' e.1)
  obtain ⟨_,_,⟨P⟩⟩ := Shrink.endPiece low
  obtain ⟨_,_,⟨Q⟩⟩ := Simultaneous.firstPiece high
  obtain ⟨B⟩ := Batching.Band.existsBand P Q
  have hb : Z.U.b ∈ Ioo (0:ℝ) 1 :=
    ⟨low.increasing,Q.interval.2.1.trans_le Q.interval.2.2⟩
  obtain ⟨l,t,⟨band⟩⟩ := bandExists J hb (fun x hx => B.reg x
    (show J.h x ∈ Icc B.l B.r by rw [show J.h x = Z.U.b from hx]; exact Ioo_subset_Icc_self B.mid))
  have reg : SideMorse.Simultaneous.Avoidance.Band J l W.b t := Z.thin.1 ▸ band
  obtain ⟨fin,sep⟩ := footFacts Z.U.high
  exact exterior (W := W) reg dim hr D γ K ck ka kb _ fin
    (fun G hg => Z.thin.1 ▸ (layerMarkings Z.U.high).1 G hg) sep dis


open scoped Manifold
open Bands (segment)
local instance : ChartedSpace BandArcSpec.Half unitInterval := BandArcSpec.chartsI

/-- Relative general position in an open subset of the cut. The only
compact manifold in the approximation argument is the source interval. -/
theorem embedRegion (D : Model J W.b) (hd : 3 ≤ d) {a b : D.M} (γ : Path a b)
    {O : Set (segment × D.M)} (ho : IsOpen O) (inV : ∀ x, (x,γ x) ∈ O)
    {C U : Set unitInterval} (cl : IsClosed C) (ends : ({0,1} : Set unitInterval) ⊆ C)
    (ou : IsOpen U) (cu : C ⊆ U)
    (sm : ContMDiffOn segment.model D.M.model ∞ (γ : segment → D.M) U)
    (rank : ∀ x ∈ C, Function.Injective (mfderiv segment.model D.M.model (γ : segment → D.M) x))
    (inj : InjOn γ C) {n : ℕ} (s : Fin n → PositionSpec.Stratum D.M)
    (low : ∀ i, (s i).domain.dim + 2 ≤ d) :
    ∃ η : Path a b, γ.Homotopic η ∧ EqOn η γ C ∧ (∀ x, (x,η x) ∈ O) ∧
      GEO12.Embedding segment D.M η ∧ ∀ x ∉ C, ∀ i, η x ∉ range (s i).incl := by
  let _ : CompactSpace segment := inferInstanceAs (CompactSpace unitInterval)
  obtain ⟨L,ol,clL,lu⟩ := normal_exists_closure_subset cl ou cu
  obtain ⟨H,h,dh⟩ := Position.smoothing segment D.M γ (closure L) O γ.continuous
    isClosed_closure ⟨U,ou,lu,sm⟩ ho inV
  let f : segment → D.M := fun x => H (1,x)
  have near (x) (hx : x ∈ C) : f =ᶠ[𝓝 x] (γ : segment → D.M) :=
    eventuallyEq_of_mem (ol.mem_nhds (clL hx)) fun y hy => h.2.2.1 1 y (subset_closure hy)
  have eq (x) (hx : x ∈ C) : f x = γ x := (near x hx).eq_of_nhds
  have interior (x) : f x ∈ D.M.model.interior D.M :=
    (D.M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
      (by change f x ∉ D.M.model.boundary D.M; rw [D.boundary]; simp)
  obtain ⟨G,g,em,_,miss⟩ := Bands.embedFamily (fun _ : Fin 1 => segment)
    (fun _ => f) (fun _ => C) (fun _ => O) s (fun _ => dh) (fun _ => interior)
    (fun _ => cl) (fun _ => (BandArcs.segmentBoundary BandArcs.standard).trans ends)
    (fun _ => ho) (fun _ => h.2.2.2 1)
    (fun _ => by change 2 * 1 < D.M.dim; rw [D.dim]; omega)
    (fun _ i => by change 1 + (s i).domain.dim < D.M.dim; rw [D.dim]; have := low i; omega)
    (fun _ x hx => by rw [(near x hx).mfderiv_eq]; exact rank x hx)
    (by
      rintro ⟨i,x⟩ hx ⟨j,y⟩ hy e
      have xy := inj hx hy ((eq x hx).symm.trans (e.trans (eq y hy)))
      cases Subsingleton.elim i j
      cases xy
      rfl)
  let ξ : Path a b := ⟨⟨f,h.1.comp (continuous_const.prodMk continuous_id)⟩,
    (eq 0 (ends (.inl rfl))).trans γ.source,(eq 1 (ends (.inr rfl))).trans γ.target⟩
  have fixed (x) (hx : x ∈ C) : G 0 (1,x) = γ x :=
    ((g 0).2.2.1 1 x hx).trans (eq x hx)
  let η : Path a b := ⟨⟨fun x => G 0 (1,x),(g 0).1.comp (continuous_const.prodMk continuous_id)⟩,
    (fixed 0 (ends (.inl rfl))).trans γ.source,(fixed 1 (ends (.inr rfl))).trans γ.target⟩
  have hξ : γ.Homotopic ξ := ⟨⟨⟨⟨H,h.1⟩,h.2.1,fun _ => rfl⟩,
    fun t x hx => h.2.2.1 t x (subset_closure (clL (ends hx)))⟩⟩
  have hη : ξ.Homotopic η := ⟨⟨⟨⟨G 0,(g 0).1⟩,(g 0).2.1,fun _ => rfl⟩,
    fun t x hx => (g 0).2.2.1 t x (ends hx)⟩⟩
  exact ⟨η,hξ.trans hη,fun x hx => fixed x hx,(g 0).2.2.2 1,em 0,miss 0⟩

theorem embed (D : Model J W.b) (hd : 3 ≤ d) {a b : D.M} (γ : Path a b)
    {V : Set D.M} (op : IsOpen V) (inV : ∀ x, γ x ∈ V)
    {C U : Set unitInterval} (cl : IsClosed C) (ends : ({0,1} : Set unitInterval) ⊆ C)
    (ou : IsOpen U) (cu : C ⊆ U)
    (sm : ContMDiffOn segment.model D.M.model ∞ (γ : segment → D.M) U)
    (rank : ∀ x ∈ C, Function.Injective (mfderiv segment.model D.M.model (γ : segment → D.M) x))
    (inj : InjOn γ C) {n : ℕ} (s : Fin n → PositionSpec.Stratum D.M)
    (low : ∀ i, (s i).domain.dim + 2 ≤ d) :
    ∃ η : Path a b, γ.Homotopic η ∧ EqOn η γ C ∧ (∀ x, η x ∈ V) ∧
      GEO12.Embedding segment D.M η ∧ ∀ x ∉ C, ∀ i, η x ∉ range (s i).incl := by
  exact embedRegion (W := W) D hd γ (O := Prod.snd ⁻¹' V) (op.preimage continuous_snd)
    inV cl ends ou cu sm rank inj s low

/-- In the current upper batch, take an embedded representative of a
prescribed path class with unchanged transverse end collars. Extra
low-dimensional submanifolds are avoided off those collars. -/
theorem arc (Z : Spanning W F) (target : Z.U.nextFeet.Nonempty)
    (dim : q+(r+1) = d) (hr : 1 ≤ r) (hd : 3 ≤ d) (D : Model J W.b)
    {a b : D.M} (γ : Path a b)
    {C U : Set unitInterval} (cl : IsClosed C) (ends : ({0,1} : Set unitInterval) ⊆ C)
    (ou : IsOpen U) (cu : C ⊆ U)
    (sm : ContMDiffOn segment.model D.M.model ∞ (γ : segment → D.M) U)
    (rank : ∀ x ∈ C, Function.Injective (mfderiv segment.model D.M.model (γ : segment → D.M) x))
    (inj : InjOn γ C) (clear : ∀ x ∈ C, ∀ T ∈ Z.U.nextFeet, D.inc (γ x) ∉ range T)
    {n : ℕ} (s : Fin n → PositionSpec.Stratum D.M) (low : ∀ i, (s i).domain.dim + 2 ≤ d) :
    ∃ η : Path a b, γ.Homotopic η ∧ EqOn η γ C ∧
      (∀ x, ∀ T ∈ Z.U.nextFeet, D.inc (η x) ∉ range T) ∧
      GEO12.Embedding segment D.M η ∧ ∀ x ∉ C, ∀ i, η x ∉ range (s i).incl := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere (q+1)) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk (r+1)) := Surgery.Radial.ballCompact
  let V := D.inc ⁻¹' (⋃ T ∈ Z.U.nextFeet, range T)ᶜ
  have op : IsOpen V := ((footFacts Z.U.high).1.isClosed_biUnion fun T ht =>
    (isCompact_range ((layerMarkings Z.U.high).1 T ht).1.continuous).isClosed).isOpen_compl.preimage
      D.inc.continuous
  have inside : C ⊆ γ ⁻¹' V := fun x hx h => by
    obtain ⟨T,ht,m⟩ := mem_iUnion₂.mp h
    exact clear x hx T ht m
  obtain ⟨L,ol,sub,fit⟩ := normal_exists_closure_subset cl (op.preimage γ.continuous) inside
  let K := (D.inc ∘ γ) '' closure L
  have ck : IsClosed K :=
    (isClosed_closure.isCompact.image (D.inc.continuous.comp γ.continuous)).isClosed
  have dis (T) (ht : T ∈ Z.U.nextFeet) : Disjoint (range T) K := by
    apply disjoint_left.mpr
    rintro _ h ⟨x,hx,rfl⟩
    exact fit hx (mem_iUnion₂.mpr ⟨T,ht,h⟩)
  have mem (x) (hx : x ∈ C) : D.inc (γ x) ∈ K := ⟨x,subset_closure (sub hx),rfl⟩
  obtain ⟨ξ,hξ,eξ,away⟩ := inBatch Z target dim hr D γ K ck
    (γ.source ▸ mem 0 (ends (.inl rfl))) (γ.target ▸ mem 1 (ends (.inr rfl))) dis
  have iv (x) : ξ x ∈ V := fun h => by
    obtain ⟨T,ht,m⟩ := mem_iUnion₂.mp h
    exact away T ht x m
  have eq : EqOn ξ γ L := fun x hx => eξ (show D.inc (γ x) ∈ K from ⟨x,subset_closure hx,rfl⟩)
  have same := eq.mono sub
  obtain ⟨η,hη,eη,mη,em,avoid⟩ := embed (W := W) D hd ξ op iv cl ends (ou.inter ol)
    (subset_inter cu sub) (sm.congr_mono (fun _ hx => eq hx.2) inter_subset_left)
    (by
      intro x hx
      have near : (ξ : segment → D.M) =ᶠ[𝓝 x] (γ : segment → D.M) :=
        eventuallyEq_of_mem (ol.mem_nhds (sub hx)) eq
      rw [near.mfderiv_eq]
      exact rank x hx)
    (fun _ hx _ hy e => inj hx hy ((same hx).symm.trans (e.trans (same hy)))) s low
  exact ⟨η,hξ.trans hη,eη.trans same,fun x T ht h => mη x (mem_iUnion₂.mpr ⟨T,ht,h⟩),em,avoid⟩

end Corridor
namespace Seam
open QuadraticData SideMorse.Simultaneous.Avoidance
variable {k j n : ℕ} {a b : ℝ} {g : Rel R} {A : Set (Sheet R k j)} {B : Set (Sheet R j k)}

/-- The inverse graph has the specified limit, even when the limiting
pair itself is on the excluded rim. -/
def Back (g : Rel R) (x y : R.W.X) :=
  ∀ {ι : Type} {l : Filter ι} {u v : ι → R.W.X}, Through g u v →
    Tendsto v l (𝓝 y) → Tendsto u l (𝓝 x)

lemma compose {h : Rel R} {x y z : R.W.X}
    (p : Back g x y) (q : Back h y z) :
    Back (R := R) (fun s t => ∃ m, g s m ∧ h m t) x z := by
  intro ι l u v along hv
  unfold Through at along
  choose w left right using along
  exact p left (q right hv)

lemma single (P : Piece J a b k j) (w : P.lower) :
    Back (R := R) P.graph w.val (P.finish w) := by
  intro ι l u v along hv
  choose z hz ht e using fun i => (along i).2.2
  have h : Tendsto z l (𝓝 (w,Exchange.last P)) := by
    apply P.exterior.1.tendsto_nhds_iff.mpr
    rw [show P.outer ∘ z = v from funext e]
    exact hv
  rw [show u = fun i => (z i).1.val from (funext hz).symm]
  exact (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp h

lemma regular (L : Layer J k j a b n g A B) {x y} (h : g x y) :
    Back g x y := by
  induction L generalizing x y with
  | empty =>
    intro ι l u v along hv
    rw [h.2]
    rwa [show u = v from funext fun i => (along i).2]
  | one P =>
    obtain ⟨_,_,z,rfl,ht,rfl⟩ := h
    have eq : z = (z.1,Exchange.last P) := Prod.ext rfl (Subtype.ext ht)
    rw [show P.outer z = P.finish z.1 from congrArg P.outer eq]
    intro ι l u v along hv
    exact single P z.1 along hv
  | join _ _ _ left right =>
    obtain ⟨m,hx,hy⟩ := h
    exact compose (left hx) (right hy)

/-- The selected free face has the swapped rim parametrization of the
original foot, through the entire batch in its given order. -/
theorem matching (L : Layer J k j a b n g A B) (T : Sheet R k j) (ht : T ∈ A) :
    ∃ G ∈ B, ∀ u : Rim k j, Back g (T (rim u)) (G (rim u.swap)) := by
  induction L generalizing T with
  | empty => exact (notMem_empty T ht).elim
  | one P =>
    obtain (rfl : T = P.foot) := ht
    refine ⟨P.free,rfl,fun u => ?_⟩
    rw [← (P.seam (P.rimBase u) u).mpr rfl]
    exact single P _
  | join L H apart left right =>
    rcases ht with ht|⟨V,hv,along⟩
    · obtain ⟨G,hg,m⟩ := left T ht
      choose Y hy using fun p => (apart _ (freeOutside L G hg p).1).resolve_left
        (freeOutside L G hg p).2
      exact ⟨Y,.inr ⟨G,hg,hy⟩,fun u => compose (m u) (regular H (hy _))⟩
    obtain ⟨G,hg,m⟩ := right V hv
    exact ⟨G,.inl hg,fun u => compose (regular L (along _)) (m u)⟩

/-- Extend a marked free face in the late level while missing any
specified closed subset there. This works also at height one. -/
theorem extend (L : Layer J k j a b n g A B) {G : Sheet R j k} (hg : G ∈ B)
    {K : Set R.W.X} (ck : IsClosed K) (off : Disjoint (range G) K) :
    ∃ C : Extended J b G, ∀ p, (C.chart p).val ∉ K := by
  have h := (TestMarkedBirth.approachLayer L).resolve_left
    (fun e => notMem_empty _ (e.2 ▸ hg))
  have dim := (TestMarkedBirth.dimLayer L).resolve_left (fun e => notMem_empty _ (e ▸ hg))
  obtain ⟨l,v,t,band,e,he⟩ := TestMarkedBirth.interiorCopy h
  have m := (layerMarkings L).2 G hg
  let f : Wall j k → level J.h b := fun p => ⟨G p,m.2.1 (mem_range_self _)⟩
  have fr : Framed R _ f := ⟨IsEmbedding.subtypeVal.of_comp_iff.mp m.1,m.2.2⟩
  have moved := he.2 _ fr
  obtain ⟨U,cu,eq⟩ := IsEmbedding.subtypeVal.isInducing.isClosed_iff.mp
    (ck.preimage (continuous_subtype_val.comp e.symm.continuous))
  have mem (x : level J.h v) : x.val ∈ U ↔ (e.symm x).val ∈ K := Set.ext_iff.mp eq x
  have dis : Disjoint (range (Subtype.val ∘ e ∘ f)) U := by
    apply disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ hx
    have z := (mem (e (f p))).mp hx
    rw [e.symm_apply_apply] at z
    exact disjoint_left.mp off (mem_range_self p) z
  obtain ⟨C,avoid⟩ := extendWall band (w := Subtype.val ∘ e ∘ f) (by omega)
    (IsEmbedding.subtypeVal.comp moved.1)
    (by rintro _ ⟨p,rfl⟩; exact (e (f p)).property) moved.2 U cu dis
  refine ⟨⟨C.radius,C.large,e.symm ∘ C.chart,⟨e.symm.isOpenEmbedding.comp C.product.1,?_⟩,?_⟩,
    fun p hp => avoid _ (mem_range_self p) ((mem _).mpr hp)⟩
  · intro z n s u x hx
    exact (C.product.2 z n s u x hx).trans (he.symm.1 _ n s (C.chart ∘ u) x rfl)
  intro p
  have eqp : C.chart (includeWall C.large p) = e (f p) := Subtype.ext (C.onWall p)
  exact congrArg Subtype.val ((congrArg e.symm eqp).trans (e.symm_apply_apply _))


lemma backWithin {X : Type} [TopologicalSpace X] {f y : X → R.W.X}
    {U : Set X} {x : X} (lim : Back g (f x) (y x))
    (along : ∀ p ∈ U, g (f p) (y p)) (cy : Continuous y) :
    ContinuousWithinAt f U x := by
  let l := comap (Subtype.val : U → X) (𝓝 x)
  have tv : Tendsto (Subtype.val : U → X) l (𝓝 x) := tendsto_comap
  have t := lim (u := f ∘ (Subtype.val : U → X)) (v := y ∘ Subtype.val)
    (fun p => along p p.property) (cy.continuousAt.tendsto.comp tv)
  change map (f ∘ (Subtype.val : U → X)) l ≤ 𝓝 (f x) at t
  unfold l at t
  rw [← map_map,map_comap_setCoe_val] at t
  exact t

/-- A late chart that contains the whole selected free face and
avoids both the original sphere and all competing free faces. -/
theorem isolated (Z : Spanning W F) {G} (hg : G ∈ Z.U.nextFaces) :
    ∃ C : Extended J Z.U.c G, ∀ p, (C.chart p).val ∉ range Z.late ∧
      ∀ Y ∈ Z.U.nextFaces, Y ≠ G → (C.chart p).val ∉ range Y := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere (q+1)) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk (r+1)) := Surgery.Radial.ballCompact
  let : CompactSpace (HandleData.Sphere (r+1)) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk (q+1)) := Surgery.Radial.ballCompact
  let K := range Z.late ∪ ⋃ Y ∈ Z.U.nextFaces \ {G}, range Y
  have ck : IsClosed K := (isCompact_range Z.framed.1.continuous).isClosed.union
    (((Longitude.finiteWalls Z.U.high).2.sdiff).isClosed_biUnion fun Y hy =>
      (isCompact_range ((layerMarkings Z.U.high).2 Y hy.1).1.continuous).isClosed)
  have dis : Disjoint (range G) K := by
    apply disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ (⟨v,hv⟩|m)
    · exact (freeOutside Z.U.high G hg p).2 ⟨_,hv ▸ Z.carried v⟩
    obtain ⟨Y,hy,w,e⟩ := mem_iUnion₂.mp m
    exact hy.2 (freeSeparate Z.U.high Y hy.1 G hg w p e)
  obtain ⟨C,hC⟩ := extend Z.U.high hg ck dis
  exact ⟨C,fun p => ⟨fun m => hC p (.inl m),fun Y hy ne m =>
    hC p (.inr (mem_iUnion₂.mpr ⟨Y,⟨hy,ne⟩,m⟩))⟩⟩

variable {G : Sheet R j k}

/-- Expand the disk coordinate of the free face at all angles together. -/
def strip (C : Extended J b G) {h : ℝ} (hh : 0 < h) (fit : 1+h < C.radius)
    (p : unitInterval × Rim k j) : Tube j k C.radius :=
  (p.2.2,⟨(1+h*p.1.val) • p.2.1.val,by
    apply mem_ball_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg (by have := p.1.property.1; positivity),
      p.2.1.property,mul_one]
    exact (add_le_add_right (mul_le_of_le_one_right hh.le p.1.property.2) _).trans_lt fit⟩)

lemma stripContinuous (C : Extended J b G) {h : ℝ} (hh : 0 < h) (fit : 1+h < C.radius) :
    Continuous (strip C hh fit) := by
  unfold strip
  fun_prop

lemma stripZero (C : Extended J b G) {h : ℝ} (hh : 0 < h) (fit : 1+h < C.radius)
    (u : Rim k j) : (C.chart (strip C hh fit (0,u))).val = G (rim u.swap) := by
  rw [← C.onWall]
  exact congrArg (Subtype.val ∘ C.chart) (Prod.ext rfl (Subtype.ext (by
    change (1+h*(0 : unitInterval).val) • u.1.val = u.1.val
    simp)))

lemma stripOff (C : Extended J b G) {h : ℝ} (hh : 0 < h) (fit : 1+h < C.radius)
    (p : unitInterval × Rim k j) (hp : p.1 ≠ 0) :
    (C.chart (strip C hh fit p)).val ∉ range G := by
  rintro ⟨v,hv⟩
  have eq := C.product.1.injective (Subtype.ext ((C.onWall v).trans hv))
  have m : v.2.val = (1+h*p.1.val) • p.2.1.val := congrArg (fun z => z.2.val) eq
  have le := v.2.property
  have pos : 0 < p.1.val := lt_of_le_of_ne p.1.property.1 (fun e => hp (Subtype.ext e.symm))
  rw [m,norm_smul,Real.norm_of_nonneg (by positivity),p.2.1.property,mul_one] at le
  linarith [mul_pos hh pos]

/-- Pull back the open part of the radial annulus and fill its limiting
circle of directions with the original parametrized rim. -/
theorem annulus (Z : Spanning W F) {T} (ht : T ∈ Z.U.nextFeet) :
    ∃ G ∈ Z.U.nextFaces, ∃ (C : Extended J Z.U.c G) (h : ℝ)
      (hh : 0 < h) (fit : 1+h < C.radius)
      (f : C(unitInterval × Rim (q+1) (r+1),R.W.X)),
      (∀ p, (C.chart p).val ∉ range Z.late ∧
        ∀ Y ∈ Z.U.nextFaces, Y ≠ G → (C.chart p).val ∉ range Y) ∧
      (∀ u, f (0,u) = T (rim u)) ∧
      (∀ p, f p ∈ level J.h Z.U.b) ∧
      ∀ p, p.1 ≠ 0 → Z.U.upper (f p) (C.chart (strip C hh fit p)).val := by
  classical
  obtain ⟨G,hg,lim⟩ := matching Z.U.high T ht
  obtain ⟨C,out⟩ := isolated Z hg
  obtain ⟨ρ,hρ,lt⟩ := exists_between C.large
  let h := ρ-1
  have hh : 0 < h := sub_pos.mpr hρ
  have fit : 1+h < C.radius := by unfold h; linarith
  let X := unitInterval × Rim (q+1) (r+1)
  let y : X → R.W.X := fun p => (C.chart (strip C hh fit p)).val
  have cy : Continuous y := continuous_subtype_val.comp
    (C.product.1.continuous.comp (stripContinuous C hh fit))
  have pre (p : X) (hp : p.1 ≠ 0) : ∃ x, Z.U.upper x (y p) := by
    refine (freeCover Z.U.high _ (C.chart (strip C hh fit p)).property).resolve_right ?_
    rintro ⟨Y,hy,m⟩
    by_cases eq : Y = G
    · subst Y
      exact stripOff C hh fit p hp m
    exact (out _).2 Y hy eq m
  let f : X → R.W.X := fun p =>
    if e : p.1 = 0 then T (rim p.2) else (pre p e).choose
  have zero (p : X) (hp : p.1 = 0) : f p = T (rim p.2) := dite_eq_left hp
  have along (p : X) (hp : p.1 ≠ 0) : Z.U.upper (f p) (y p) := by
    unfold f
    rw [dite_eq_right hp]
    exact (pre p hp).choose_spec
  have back (p : X) : Back Z.U.upper (f p) (y p) := by
    by_cases e : p.1 = 0
    · rw [zero p e,show y p = G (rim p.2.swap) from by
        obtain ⟨s,u⟩ := p
        change s = 0 at e
        subst s
        exact stripZero C hh fit u]
      exact lim _
    exact regular Z.U.high (along p e)
  have mark := (layerMarkings Z.U.high).1 T ht
  have cf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro p
    let U : Set X := {v | v.1 = 0}
    have outer : ContinuousWithinAt f Uᶜ p := backWithin (back p) along cy
    by_cases hp : p ∈ U
    · have cr : Continuous (fun v : X => T (rim v.2)) :=
        mark.1.continuous.comp (by unfold rim; fun_prop)
      have inner : ContinuousWithinAt f U p :=
        cr.continuousWithinAt.congr (fun v hv => zero v hv) (zero p hp)
      simpa only [union_compl_self,continuousWithinAt_univ] using inner.union outer
    have cl : IsClosed U := isClosed_eq continuous_fst continuous_const
    exact outer.continuousAt (cl.isOpen_compl.mem_nhds hp)
  refine ⟨G,hg,C,h,hh,fit,⟨f,cf⟩,out,fun u => zero (0,u) rfl,?_,along⟩
  intro p
  by_cases hp : p.1 = 0
  · exact mark.2.1 ⟨_,(zero p hp).symm⟩
  exact (layerLevels Z.U.high _ _ (along p hp)).1


/-- At a fixed normal angle this gives the disk, or its boundary,
with the subset smooth structure in both directions. -/
lemma slice (C : Extended J b G) {h : ℝ} (hh : 0 < h) (fit : 1+h < C.radius)
    (z : HandleData.Sphere j) {X : Type} [TopologicalSpace X] [CompactSpace X]
    (i : X → V k) (ci : Continuous i) (inj : Function.Injective i)
    (bound : ∀ x, ‖i x‖ ≤ 1) :
    ∃ f : X → R.W.X, Embedded J b (ambient i) f ∧
      ∀ x, ∃ p : Tube j k C.radius, p.1 = z ∧ p.2.val = (1+h) • i x ∧
        f x = (C.chart p).val := by
  let := R.W.smooth.topologicalManifold.hausdorff
  have pos : 0 < 1+h := by positivity
  let m : X → Tube j k C.radius := fun x => (z,⟨(1+h) • i x,by
    apply mem_ball_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg pos.le]
    exact (mul_le_of_le_one_right pos.le (bound x)).trans_lt fit⟩)
  have cm : Continuous m := by unfold m; fun_prop
  have im : Function.Injective m := by
    intro x y e
    have a : (1+h) • i x = (1+h) • i y := congrArg (fun p => p.2.val) e
    exact inj (smul_right_injective _ pos.ne' a)
  let f := Subtype.val ∘ C.chart ∘ m
  have emb : IsEmbedding f := IsEmbedding.subtypeVal.comp
    (C.product.1.isEmbedding.comp (cm.isClosedEmbedding im).isEmbedding)
  refine ⟨f,⟨emb,?_,?_⟩,fun x => ⟨m x,rfl,rfl,rfl⟩⟩
  · rintro _ ⟨x,rfl⟩
    exact (C.chart (m x)).property
  intro v n s p x _
  refine Iff.trans ?_ (C.product.2 _ n s (m ∘ p) x rfl)
  constructor
  · intro hp
    exact ⟨mapAmbient hp (fun _ => z.val) contDiff_const,
      mapAmbient hp (fun y => (1+h) • y) (by fun_prop)⟩
  intro hp
  have t : ambient (fun a => (1+h) • i a) s p x := hp.2
  have inv := mapAmbient t (fun y => (1+h)⁻¹ • y) (by fun_prop)
  simpa only [Function.comp_def,inv_smul_smul₀ pos.ne'] using inv

/-- A parallel sphere in the early exterior, with its parametrized
spanning disk in the actual late level. -/
structure Parallel (Z : Spanning W F) (T : Sheet R (q+1) (r+1)) where
  copy : HandleData.Sphere (q+1) → R.W.X
  cap : Disk (q+1) → R.W.X
  smooth : Embedded J Z.U.b (ambient Subtype.val) copy
  disk : Embedded J Z.U.c (ambient Subtype.val) cap
  clean : Disjoint (range cap) (range Z.late)
  boundary : ∀ s, Z.U.upper (copy s) (cap ⟨s.val,s.property.le⟩)
  motion : C(unitInterval × HandleData.Sphere (q+1),R.W.X)
  inside : ∀ p, motion p ∈ level J.h Z.U.b
  start : ∀ s, motion (0,s) = axis T s
  finish : ∀ s, motion (1,s) = copy s
  frame : ∃ G ∈ Z.U.nextFaces, ∃ (C : Extended J Z.U.c G)
      (z : HandleData.Sphere (r+1)) (h : ℝ), 0 < h ∧ 1+h < C.radius ∧
      (∀ p, (C.chart p).val ∉ range Z.late ∧
        ∀ Y ∈ Z.U.nextFaces, Y ≠ G → (C.chart p).val ∉ range Y) ∧
      ∀ x : Disk (q+1), ∃ p : Tube (r+1) (q+1) C.radius, p.1 = z ∧ p.2.val = (1+h) • x.val ∧
        cap x = (C.chart p).val

theorem parallel (Z : Spanning W F) {T} (ht : T ∈ Z.U.nextFeet)
    (z : HandleData.Sphere (r+1)) : Nonempty (Parallel Z T) := by
  let : CompactSpace (HandleData.Sphere (q+1)) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk (q+1)) := Surgery.Radial.ballCompact
  obtain ⟨G,hg,C,h,hh,fit,f,clear,zero,inside,along⟩ := annulus Z ht
  obtain ⟨cap,disk,coord⟩ := slice C hh fit z (X := Disk (q+1)) Subtype.val
    continuous_subtype_val Subtype.val_injective (fun v => v.property)
  obtain ⟨y,sm,cy⟩ := slice C hh fit z (X := HandleData.Sphere (q+1)) Subtype.val
    continuous_subtype_val Subtype.val_injective (fun v => v.property.le)
  let X := HandleData.Sphere (q+1)
  let copy : X → R.W.X := fun s => f (1,s,z)
  have endpt (s : X) : y s = (C.chart (strip C hh fit (1,s,z))).val := by
    obtain ⟨p,e,m,eq⟩ := cy s
    rw [eq]
    apply congrArg (Subtype.val ∘ C.chart)
    refine Prod.ext e (Subtype.ext ?_)
    change p.2.val = (1+h*(1 : unitInterval).val) • s.val
    simpa using m
  have pass : Through Z.U.upper copy y := by
    intro s
    rw [endpt]
    exact along (1,s,z) one_ne_zero
  have rimEq (s : X) : cap ⟨s.val,s.property.le⟩ = y s := by
    obtain ⟨p,e,m,eq⟩ := coord ⟨s.val,s.property.le⟩
    obtain ⟨p',e',m',eq'⟩ := cy s
    rw [eq,eq']
    exact congrArg (Subtype.val ∘ C.chart) (Prod.ext (e.trans e'.symm)
      (Subtype.ext (m.trans m'.symm)))
  have mark := (layerMarkings Z.U.high).1 T ht
  let Y := ↥(level J.h Z.U.b)
  let a : C(X,Y) := ⟨fun s => ⟨axis T s,mark.2.1 (mem_range_self _)⟩,
    (axisContinuous mark).subtype_mk _⟩
  let m : C(X,Y) := ⟨fun s => ⟨f (0,s,z),inside _⟩,
    (f.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).subtype_mk _⟩
  let b : C(X,Y) := ⟨fun s => ⟨f (1,s,z),inside _⟩,
    (f.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).subtype_mk _⟩
  let v : unitInterval → Disk (r+1) := fun t => ⟨t.val • z.val,by
    rw [norm_smul,Real.norm_of_nonneg t.property.1,z.property,mul_one]
    exact t.property.2⟩
  have cv : Continuous v := (continuous_subtype_val.smul continuous_const).subtype_mk _
  let H : a.Homotopy m := ⟨⟨fun p => ⟨T (p.2,v p.1),mark.2.1 (mem_range_self _)⟩,
    (mark.1.continuous.comp (continuous_snd.prodMk (cv.comp continuous_fst))).subtype_mk _⟩,
    fun s => Subtype.ext (congrArg T (Prod.ext rfl (Subtype.ext (by simp [v,Crossing.disk])))),
    fun s => Subtype.ext ((congrArg T (show (s,v 1) = rim (s,z) from
      Prod.ext rfl (Subtype.ext (by simp [v,rim])))).trans (zero (s,z)).symm)⟩
  let I : m.Homotopy b := ⟨⟨fun p => ⟨f (p.1,p.2,z),inside _⟩,
    (f.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).subtype_mk _⟩,
    fun _ => rfl,fun _ => rfl⟩
  refine ⟨⟨copy,cap,(throughEmbedded _ Z.U.high pass).mpr sm,disk,?_,
    fun s => by rw [rimEq]; exact pass s,
    ⟨fun p => ((H.trans I) p).val,continuous_subtype_val.comp (H.trans I).continuous⟩,
    fun p => ((H.trans I) p).property,fun s => congrArg Subtype.val ((H.trans I).apply_zero s),
    fun s => congrArg Subtype.val ((H.trans I).apply_one s),
    ⟨G,hg,C,z,h,hh,fit,clear,coord⟩⟩⟩
  apply disjoint_left.mpr
  rintro _ ⟨v,rfl⟩
  obtain ⟨p,_,_,e⟩ := coord v
  rw [e]
  exact (clear p).1


namespace Parallel
variable {T : Sheet R (q+1) (r+1)} {Z : Spanning W F} (P : Parallel Z T)

lemma exterior (s : HandleData.Sphere (q+1)) (Y) (hy : Y ∈ Z.U.nextFeet) :
    P.copy s ∉ range Y := by
  rintro ⟨p,hp⟩
  exact (footOutside Z.U.high Y hy p).2 ⟨_,by rw [hp]; exact P.boundary s⟩

lemma apart : Disjoint (range P.copy) (range Z.early) := by
  apply disjoint_left.mpr
  rintro _ ⟨s,rfl⟩ ⟨p,hp⟩
  have eq := (layerUnique Z.U.high).1 _ _ _ (P.boundary s)
    (show Z.U.upper (P.copy s) (Z.late p) by rw [← hp]; exact Z.carried p)
  exact disjoint_left.mp P.clean (mem_range_self _) ⟨p,eq.symm⟩

/-- Transfer the radial motion into the original smooth model of the cut.
Its tracks select the paths to use before restoring the radial tail. -/
lemma radial (D : Model J W.b) {B : Datum D.M q r}
    (rep : Represents (W := W) D B T) (P : Parallel Z T) :
    ∃ H : C(unitInterval × S q,D.M), (∀ s, H (0,s) = core B s) ∧
      ∀ s, D.inc (H (1,s)) = P.copy ((sphereChange q).hom.map s) := by
  let i : unitInterval × S q → unitInterval × HandleData.Sphere (q+1) :=
    fun p => (p.1,(sphereChange q).hom.map p.2)
  have ci : Continuous i := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  let g : unitInterval × S q → level J.h W.b := fun p =>
    ⟨P.motion (i p),Z.thin.1 ▸ P.inside _⟩
  have cg : Continuous g := (P.motion.continuous.comp ci).subtype_mk _
  let H : C(unitInterval × S q,D.M) := ⟨D.equiv.symm ∘ g,D.equiv.symm.continuous.comp cg⟩
  have eq (p) : D.inc (H p) = P.motion (i p) :=
    congrArg Subtype.val (D.equiv.apply_symm_apply (g p))
  exact ⟨H,fun s => D.emb.injective ((eq (0,s)).trans ((P.start _).trans (rep s).symm)),
    fun s => (eq (1,s)).trans (P.finish _)⟩


/-- The joining path runs to the exterior copy. Reattaching its radial
tail recovers exactly the prescribed homotopy class in the cut. -/
theorem route (dim : q+(r+1) = d) (hr : 1 ≤ r) (D : Model J W.b)
    {A B : Datum D.M q r} (ha : Represents (W := W) D A Z.early)
    (hb : Represents (W := W) D B T) (ht : T ∈ Z.U.nextFeet)
    (P : Parallel Z T) {u v : S q} (δ : Path (core A u) (core B v)) :
    ∃ H : C(unitInterval × S q,D.M), (∀ s, H (0,s) = core B s) ∧
      (∀ s, D.inc (H (1,s)) = P.copy ((sphereChange q).hom.map s)) ∧
      ∃ (γ : Path (core A u) (H (1,v))) (w : Path (core B v) (H (1,v))),
        (∀ t, w t = H (t,v)) ∧ (γ.trans w.symm).Homotopic δ ∧
        ∀ t Y, Y ∈ Z.U.nextFeet → D.inc (γ t) ∉ range Y := by
  let := R.W.smooth.topologicalManifold.hausdorff
  obtain ⟨H,h0,h1⟩ := radial D hb P
  let w : Path (core B v) (H (1,v)) :=
    ⟨⟨fun t => H (t,v),H.continuous.comp (continuous_id.prodMk continuous_const)⟩,h0 v,rfl⟩
  let K := ({D.inc (core A u),D.inc (H (1,v))} : Set R.W.X)
  have ck : IsClosed K := (finite_singleton _ |>.insert _).isClosed
  have dis (Y) (hy : Y ∈ Z.U.nextFeet) : Disjoint (range Y) K := by
    apply disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ (e | e)
    · change Y p = D.inc (core A u) at e
      rw [ha u] at e
      exact (footOutside Z.U.high Y hy p).2 ⟨_,by rw [e]; exact Z.carried _⟩
    · change Y p = D.inc (H (1,v)) at e
      exact P.exterior ((sphereChange q).hom.map v) Y hy ⟨p,e.trans (h1 v)⟩
  obtain ⟨γ,hγ,_,miss⟩ := Corridor.inBatch Z ⟨T,ht⟩ dim hr D (δ.trans w) K ck
    (.inl rfl) (.inr rfl) dis
  refine ⟨H,h0,h1,γ,w,fun _ => rfl,?_,fun t Y hy => miss Y hy t⟩
  open Path.Homotopic in
    exact (hγ.symm.hcomp (Path.Homotopic.refl w.symm)).trans
      ((trans_assoc δ w w.symm).trans
        (((Path.Homotopic.refl δ).hcomp (trans_symm w)).trans (trans_refl δ)))

end Parallel
end Seam

namespace Rollover
open BandRounding.Sweep BandEndpointModel NormedSpace
open Rounding Atlas
variable {c : ℝ} {u v : S q} {L : BandPinch.Orth q} {h d₀ η : ℝ}

/-- The angular slice of the extended late face, in ordinary vector coordinates.
Only points of norm less than 1+η are used. -/
structure Face (J : Height R) (c : ℝ) (q : ℕ) (η : ℝ) where
  disk : V (q+1) → R.W.X
  level_mem : ∀ x, ‖x‖ < 1+η → disk x ∈ level J.h c
  inj : InjOn disk {x | ‖x‖ < 1+η}
  cont : ∀ x, ‖x‖ < 1+η → ContinuousAt disk x
  tests : ∀ {n : ℕ} {s : Set (Euclidean n)} {o : s} (g : s → V (q+1)),
    ContinuousAt g o → ‖g o‖ < 1+η →
    (ambient id s g o ↔ charts R.W.smooth s (disk ∘ g) o)

/-- A flat patch at the end of the graph displacement. The portion
outside the patch is clear of the closed disk swept out inside it. -/
structure Flat (J : Height R) (c : ℝ) (u v : S q) (L : BandPinch.Orth q)
    (h d₀ η : ℝ) where
  Y : Face J c q η
  U : unitInterval × S q → R.W.X
  stage : LayerSweepExtension.Stage J c U
  pos : 0 < h
  depth : d₀ ∈ Ioo (0:ℝ) η
  align : L u.val = v.val
  size : ∀ p, ⟪u.val,p⟫_ℝ = 0 → ‖p‖ ≤ h → (1+d₀)*‖v.val + L p‖ < 1+η
  flat : ∀ a : S q, ∀ p, ⟪u.val,p⟫_ℝ = 0 → a.val = ξ u p → ‖p‖ ≤ h →
    U (1,a) = Y.disk ((1+d₀) • (v.val + L p))
  clear : ∀ a : S q, h < distSlope u h a → ∀ p, ⟪u.val,p⟫_ℝ = 0 → ‖p‖ ≤ h →
    ∀ x, ‖x‖ ≤ (1+d₀)*‖v.val + L p‖ → Y.disk x ≠ U (1,a)

namespace Flat
variable (B : Flat J c u v L h d₀ η)
  (M : BandRounding.Sweep.Window v (opposite v) d₀ η)

def image {L : BandPinch.Orth q} (t : ℝ) (p : V (q+1)) := M.sweep v.val t (L p)
def point {L : BandPinch.Orth q} (t : ℝ) (p : V (q+1)) := (1+d₀) • image (L := L) M t p
def turn (z : unitInterval × S q) : R.W.X :=
  if distSlope u h z.2 ≤ h then B.Y.disk (point (L := L) M z.1 (read u z.2)) else B.U (1,z.2)

include B in
lemma perp {p : V (q+1)} (hp : ⟪u.val,p⟫_ℝ = 0) : ⟪v.val,L p⟫_ℝ = 0 := by
  rw [← B.align,L.inner_map_map,hp]

include B in
lemma bound (t : unitInterval) {p : V (q+1)} (hp : ⟪u.val,p⟫_ℝ = 0) :
    ‖point (L := L) M t p‖ ≤ (1+d₀)*‖v.val + L p‖ := by
  have h0 : 0 < 1+d₀ := by linarith [B.depth.1]
  rw [point,norm_smul,Real.norm_of_nonneg h0.le]
  exact mul_le_mul_of_nonneg_left (M.bound (BandPinch.unitNorm v) (B.perp hp) t) h0.le

include B in
lemma fits (t : unitInterval) {p : V (q+1)} (hp : ⟪u.val,p⟫_ℝ = 0) (small : ‖p‖ ≤ h) :
    ‖point (L := L) M t p‖ < 1+η := (B.bound M t hp).trans_lt (B.size p hp small)

include B in
lemma atEnd {p : V (q+1)} (hp : ⟪u.val,p⟫_ℝ = 0) :
    1 < ‖point (L := L) M 1 p‖ := by
  have h0 : 0 < 1+d₀ := by linarith [B.depth.1]
  rw [point,norm_smul,Real.norm_of_nonneg h0.le]
  exact M.endBound.trans_le (mul_le_mul_of_nonneg_left
    (M.finish_bound (BandPinch.unitNorm v) (B.perp hp)) h0.le)

include B in
lemma slope {a : S q} (ha : distSlope u h a ≤ h) :
    0 < ⟪u.val,a.val⟫_ℝ ∧ ⟪u.val,read u a⟫_ℝ = 0 ∧ a.val = ξ u (read u a) ∧
      ‖read u a‖ ≤ h := by
  obtain ⟨north,hp,ea,en,_⟩ := chart B.pos (ha.trans (by linarith [B.pos] : h ≤ 3*h))
  exact ⟨north,hp,ea,en.trans_le ha⟩

lemma first (a : S q) : B.turn M (0,a) = B.U (1,a) := by
  unfold turn
  split
  · next ha =>
      obtain ⟨_,hp,ea,le⟩ := B.slope ha
      rw [point,image,show (0 : unitInterval).val = (0 : ℝ) from rfl,M.start]
      exact (B.flat a _ hp ea le).symm
  rfl

lemma separate (t : unitInterval) {a b : S q} (ha : distSlope u h a ≤ h)
    (hb : h < distSlope u h b) : B.turn M (t,a) ≠ B.turn M (t,b) := by
  obtain ⟨_,hp,_,le⟩ := B.slope ha
  rw [turn,ite_eq_left ha,turn,ite_eq_right hb.not_ge]
  exact B.clear b hb _ hp le _ (B.bound M t hp)

lemma oneToOne (t : unitInterval) : Function.Injective (fun x => B.turn M (t,x)) := by
  intro a b eq
  rcases le_or_gt (distSlope u h a) h with ha|ha <;>
    rcases le_or_gt (distSlope u h b) h with hb|hb
  · obtain ⟨_,pa,ea,la⟩ := B.slope ha
    obtain ⟨_,pb,eb,lb⟩ := B.slope hb
    simp only [turn,ite_eq_left ha,ite_eq_left hb] at eq
    have ex := B.Y.inj (B.fits M t pa la) (B.fits M t pb lb) eq
    have ne : 1+d₀ ≠ 0 := by linarith [B.depth.1]
    have ep := L.injective (M.inj (BandPinch.unitNorm v) t (B.perp pa) (B.perp pb)
      (smul_right_injective (V (q+1)) ne ex))
    exact Subtype.ext (ea.trans ((congrArg (ξ u) ep).trans eb.symm))
  · exact (B.separate M t ha hb eq).elim
  · exact (B.separate M t hb ha eq.symm).elim
  · apply B.stage.inj 1
    simpa only [turn,ite_eq_right ha.not_ge,ite_eq_right hb.not_ge] using eq

lemma atLevel (z : unitInterval × S q) : B.turn M z ∈ level J.h c := by
  unfold turn
  split
  · next ha =>
      obtain ⟨_,hp,_,le⟩ := B.slope ha
      exact B.Y.level_mem _ (B.fits M z.1 hp le)
  exact B.stage.atLevel _


include B in
lemma distCont : Continuous (distSlope u h) :=
  (BandPinch.radiusCont u (by linarith [B.pos] : 0 < 2*h)).mul continuous_const

include B in
lemma readCont {a : S q} (ha : distSlope u h a ≤ h) : ContinuousAt (read u) a :=
  (proj_regular u (B.slope ha).1).self_of_nhds.continuousAt.comp
    continuous_subtype_val.continuousAt

lemma pointSmooth (L : BandPinch.Orth q) :
    ContDiff ℝ ∞ (fun p : ℝ × V (q+1) => point (L := L) M p.1 p.2) :=
by
  have l : ContDiff ℝ ∞ (fun p : ℝ × V (q+1) => (p.1,L p.2)) := by fun_prop
  have m := (M.smooth v.val).comp l
  exact m.const_smul (1+d₀)

lemma stationary {a : S q} (large : M.B ≤ (distSlope u h a)^2) (t : unitInterval) :
    B.turn M (t,a) = B.U (1,a) := by
  by_cases ha : distSlope u h a ≤ h
  · obtain ⟨_,hp,ea,le⟩ := B.slope ha
    have hb : M.b ≤ ‖L (read u a)‖^2 := by
      rw [L.norm_map,(chart B.pos (ha.trans (by linarith [B.pos] : h ≤ 3*h))).2.2.2.1]
      exact M.rim.le.trans large
    rw [turn,ite_eq_left ha,point,image,M.outside _ _ _ hb]
    exact (B.flat _ _ hp ea le).symm
  exact ite_eq_right ha

lemma branches (size : M.B < h^2) (a : S q) :
    (∀ᶠ x in 𝓝 a, ∀ t, B.turn M (t,x) = B.U (1,x)) ∨
    (∀ᶠ x in 𝓝 a, distSlope u h x ≤ h) := by
  rcases lt_or_ge (distSlope u h a) h with lt|ge
  · exact .inr ((B.distCont.continuousAt.eventually (gt_mem_nhds lt)).mono
      fun _ hx => le_of_lt hx)
  have big : M.B < (distSlope u h a)^2 := size.trans_le (by nlinarith [B.pos])
  exact .inl ((((B.distCont.pow 2).continuousAt).eventually
    (lt_mem_nhds big)).mono fun _ hx => B.stationary M (le_of_lt hx))

set_option maxHeartbeats 1600000 in
lemma cont (size : M.B < h^2) : Continuous (B.turn M) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,a⟩
  rcases B.branches M size a with outside|inside
  · have cU : Continuous (fun z : unitInterval × S q => B.U (1,z.2)) :=
      B.stage.continuous.comp (continuous_const.prodMk continuous_snd)
    apply (cU.continuousAt (x := (t,a))).congr
    filter_upwards [continuousAt_snd.eventually outside] with z hz
    exact (hz z.1).symm
  have ha := inside.self_of_nhds
  obtain ⟨_,hp,_,le⟩ := B.slope ha
  have snd : ContinuousAt (@Prod.snd unitInterval (S q)) (t,a) := continuousAt_snd
  have fst : ContinuousAt (fun z : unitInterval × S q => z.1.val) (t,a) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt
  have rp := ContinuousAt.comp (g := read u) (f := @Prod.snd unitInterval (S q))
    (x := (t,a)) (B.readCont ha) snd
  have cp := fst.prodMk rp
  have cp' := (pointSmooth M L).continuous.continuousAt.comp cp
  have cd := ContinuousAt.comp (g := B.Y.disk)
    (f := fun z : unitInterval × S q => point (L := L) M z.1 (read u z.2))
    (x := (t,a)) (B.Y.cont _ (B.fits M t hp le)) cp'
  apply cd.congr
  filter_upwards [continuousAt_snd.eventually inside] with z hz
  rw [turn,ite_eq_left hz]; rfl

set_option maxHeartbeats 1600000 in
lemma smoothStage (size : M.B < h^2) :
    LayerSweepExtension.Stage J c (B.turn M) := by
  refine ⟨B.atLevel M,B.cont M size,B.oneToOne M,?_⟩
  intro n s o g hg
  rcases B.branches M size (g o) with outside|inside
  · have eq (f : s → unitInterval) : (fun x => B.turn M (f x,g x)) =ᶠ[𝓝 o]
        fun x => B.U (1,g x) := (hg.eventually outside).mono fun _ h => h _
    have ct : Plot (fun _ : s => (1 : unitInterval).val) o :=
      ⟨univ,isOpen_univ,trivial,fun _ => (1:ℝ),contDiff_const.contDiffOn,EventuallyEq.rfl⟩
    exact ⟨fun f _ h => (DGlue.chartsCongr R.W.smooth (eq f)).mpr
        ((B.stage.tests hg).1 (fun _ => 1) ct h),
      fun t h => (B.stage.tests hg).2 1 ((DGlue.chartsCongr R.W.smooth (eq fun _ => t)).mp h)⟩
  have ha := inside.self_of_nhds
  have ev := hg.eventually inside
  obtain ⟨north,hp,_,le⟩ := B.slope ha
  let p : s → V (q+1) := fun x => read u (g x)
  have cp : ContinuousAt p o := (B.readCont ha).comp hg
  let X (f : s → unitInterval) := fun x => point (L := L) M (f x) (p x)
  have test (f : s → unitInterval) (cf : ContinuousAt (fun x => (f x).val) o) :
      Plot (X f) o ↔ charts R.W.smooth s (fun x => B.turn M (f x,g x)) o := by
    have ct := (pointSmooth M L).continuous.continuousAt.comp (cf.prodMk cp)
    refine (B.Y.tests (X f) ct (B.fits M (f o) hp le)).trans (DGlue.chartsCongr _ ?_)
    filter_upwards [ev] with x hx
    rw [turn,ite_eq_left hx]; rfl
  constructor
  · intro f hf hg'
    have ft : Plot (fun x => (f x).val) o := hf
    have ps : Plot p o := Rounding.plot_comp_near
      (g := fun x => (g x).val) hg' (proj_regular u north) EventuallyEq.rfl
    apply (test f ft.cont).mp
    exact (ft.pair ps).comp isOpen_univ trivial (pointSmooth M L).contDiffOn EventuallyEq.rfl
  intro t ht
  have px := (test (fun _ => t) continuousAt_const).mpr ht
  have pos : 1+d₀ ≠ 0 := by linarith [B.depth.1]
  have img : Plot (fun x => M.sweep v.val t (L (p x))) o := by
    apply px.comp isOpen_univ trivial (H := fun y => (1+d₀)⁻¹ • y) (by fun_prop)
    exact Eventually.of_forall fun _ => inv_smul_smul₀ pos _
  obtain ⟨I,dI,hI⟩ := M.inverse (BandPinch.unitNorm v) (B.perp hp) t
  have lp : Plot (fun x => L (p x)) o := by
    apply Rounding.plot_comp_near img dI
    filter_upwards [ev,(L.continuous.continuousAt.comp cp).eventually hI] with x hx hh
    exact hh (B.perp (B.slope hx).2.1)
  have ps : Plot p o := lp.comp isOpen_univ trivial L.symm.contDiff.contDiffOn
    (Eventually.of_forall fun _ => L.symm_apply_apply _)
  apply Rounding.plot_comp_near ps (slope_regular u hp)
  filter_upwards [ev] with x hx
  exact (B.slope hx).2.2.1.symm


lemma far (size : M.B < h^2) {a : S q} (ha : h ≤ distSlope u h a) :
    B.turn M (1,a) = B.U (1,a) :=
  B.stationary M (by nlinarith [B.pos]) 1

lemma center (L : BandPinch.Orth q) : image (L := L) M 1 0 = -v.val := by
  have ne := pow_ne_zero 2 M.scale.ne'
  rw [image,map_zero,M.end_inner _ _ (by simpa using M.positive.le)]
  simp [Profile.round,mul_div_cancel_right₀ _ ne]
  norm_num

include B in
lemma positive {p : V (q+1)} (hp : ⟪u.val,p⟫_ℝ = 0) (ne : p ≠ 0) :
    0 < ⟪L p,image (L := L) M 1 p⟫_ℝ := by
  have hv : ⟪L p,v.val⟫_ℝ = 0 := (real_inner_comm _ _).trans (B.perp hp)
  simp only [image,Profile.sweep,inner_add_right,real_inner_smul_right,hv,mul_zero,zero_add,
    real_inner_self_eq_norm_sq]
  exact mul_pos (M.factor_pos 1 (sq_nonneg _))
    (sq_pos_of_pos (by rw [L.norm_map]; exact norm_pos_iff.mpr ne))

end Flat

/-- Data for the first stage, before sweeping the flat patch. All equations
on the early side are expressed in the original cut model. -/
structure Rail (Z : Spanning W F) (D : Model J W.b) (A B : Datum D.M q r)
    (u v : S q) (L : BandPinch.Orth q) (δ : Path (core A u) (core B v)) where
  h : ℝ
  η : ℝ
  d₀ : ℝ
  face : Flat J Z.U.c u v L h d₀ η
  initial : ∀ a, face.U (0,a) = axis Z.late ((sphereChange q).hom.map a)
  P : S q × Ioo (0:ℝ) η → D.M
  cont : Continuous P
  radial : ∀ w (s : Ioo (0:ℝ) η), Z.U.upper (D.inc (P (w,s)))
    (face.Y.disk ((1+s.val) • w.val))
  path : Path (core A u) (P (v,⟨d₀,face.depth⟩))
  Q : ∀ w, Path (core B w) (P (w,⟨d₀,face.depth⟩))
  paths : Continuous (fun a : S q × unitInterval => Q a.1 a.2)
  based : (path.trans (Q v).symm).Homotopic δ
  τ : ℝ
  b : ℝ
  near : τ ∈ Ioo (0:ℝ) 1
  speed : 0 < b
  K : S q × ℝ → D.M
  e : S q → ℝ
  ck : ContinuousOn K (N u h ×ˢ Icc (-1) 1)
  ce : Continuous e
  start : ∀ a ∈ N u h, K (a,-1) = core A a ∧ e a ∈ Icc (-1) 1
  axis_eq : ∀ t : unitInterval, K (u,2*t.val-1) = path t
  high : ∀ a ∈ N u h, ∀ t ∈ Ioc τ 1, ∃ w : S q, w.val = L a.val ∧
    ∃ s : Ioo (0:ℝ) η, s.val = d₀+b*(1-t) ∧ K (a,t) = P (w,s)
  unchanged : ∀ a ∉ N u h, face.U (1,a) = face.U (0,a)
  graph : ∀ a ∈ N u h, Z.U.upper (D.inc (K (a,e a))) (face.U (1,a))
  outer : ∀ (a : S q) (p : V (q+1)), ⟪u.val,p⟫_ℝ = 0 → a.val = ξ u p →
    2*h ≤ ‖p‖ → e a = -1
  join : ∀ (a : S q) (p : V (q+1)), ⟪u.val,p⟫_ℝ = 0 → a.val = ξ u p →
    ‖p‖ = h → τ < e a ∧ (1+d₀)*‖v.val+L p‖-1 = d₀+b*(1-e a)

namespace Rail
variable {Z : Spanning W F} {A B : Datum D.M q r} {δ : Path (core A u) (core B v)}
  (G : Rail Z D A B u v L δ)
  (M : BandRounding.Sweep.Window v (opposite v) G.d₀ G.η)

lemma endInside (a : S q) (p : V (q+1)) (hp : ⟪u.val,p⟫_ℝ = 0)
    (ea : a.val = ξ u p) (le : ‖p‖ ≤ G.h) :
    ∃ w : S q, w.val = normalize (Flat.image (L := L) M 1 p) ∧
      ∃ s : Ioo (0:ℝ) G.η, s.val = (1+G.d₀)*‖Flat.image (L := L) M 1 p‖-1 ∧
        Z.U.upper (D.inc (G.P (w,s))) (G.face.turn M (1,a)) := by
  let x := Flat.image (L := L) M 1 p
  have pos : 0 < 1+G.d₀ := by linarith [G.face.depth.1]
  have lo : 1 < (1+G.d₀)*‖x‖ := by
    simpa only [Flat.point,norm_smul,Real.norm_of_nonneg pos.le] using G.face.atEnd M hp
  have hi : (1+G.d₀)*‖x‖ < 1+G.η := by
    have m := G.face.fits M 1 hp le
    rw [Flat.point,norm_smul,Real.norm_of_nonneg pos.le] at m
    exact m
  have nx : x ≠ 0 := by intro h; rw [h,norm_zero,mul_zero] at lo; exact zero_lt_one.not_ge lo.le
  let w : S q := ⟨normalize x,mem_sphere_zero_iff_norm.mpr (norm_normalize nx)⟩
  let s : Ioo (0:ℝ) G.η := ⟨(1+G.d₀)*‖x‖-1,by constructor <;> linarith⟩
  refine ⟨w,rfl,s,rfl,?_⟩
  have eq : (1+s.val) • w.val = (1+G.d₀) • x := by
    change (1+((1+G.d₀)*‖x‖-1)) • normalize x = _
    rw [add_sub_cancel, mul_smul,norm_smul_normalize]
  have r := G.radial w s
  rw [eq] at r
  have dist := distance G.face.pos hp ea (by linarith [G.face.pos])
  rw [Flat.turn,ite_eq_left (dist.trans_le le),(recover hp ea).2]
  exact r

lemma replacement (size : M.B < G.h^2)
    (ha : Represents (W := W) D A Z.early) :
    ∃ f : S q → D.M, Continuous f ∧
      ∀ a, Z.U.upper (D.inc (f a)) (G.face.turn M (1,a)) := by
  have pick (a) : ∃ x : D.M, Z.U.upper (D.inc x) (G.face.turn M (1,a)) := by
    rcases le_or_gt G.h (distSlope u G.h a) with h|h
    · rw [G.face.far M size h]
      by_cases hz : a ∈ N u G.h
      · exact ⟨_,G.graph a hz⟩
      rw [G.unchanged a hz,G.initial]
      exact ⟨core A a,by rw [ha]; exact Z.carried _⟩
    obtain ⟨_,hp,ea,le⟩ := G.face.slope h.le
    obtain ⟨w,_,s,_,rel⟩ := G.endInside M a _ hp ea le
    exact ⟨_,rel⟩
  choose f hf using pick
  refine ⟨f,?_,hf⟩
  apply D.emb.isInducing.continuous_iff.mpr
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Seam.regular Z.U.high (hf a) (u := D.inc ∘ f)
    (v := fun b => G.face.turn M (1,b)) hf
  exact ((G.face.cont M size).comp (continuous_const.prodMk continuous_id)).continuousAt


lemma compare (hq : 2 ≤ q) (hr : 2 ≤ r) (size : M.B < G.h^2)
    (ha : Represents (W := W) D A Z.early) :
    ∃ (f : C(S q,D.M)) (H : C(unitInterval × S q,D.M)),
      BandPinchSpec.Model A B u v L (G.path.trans (G.Q v).symm) G.h f ∧
      (∀ a, Z.U.upper (D.inc (H (0,a))) (G.face.turn M (1,a))) ∧
      (∀ a, H (1,a) = f a) ∧ (∀ t a, a ∉ N u G.h → H (t,a) = core A a) := by
  obtain ⟨Y,cy,hy⟩ := G.replacement M size ha
  have unique (a) (x : D.M) (e : Z.U.upper (D.inc x) (G.face.turn M (1,a))) :
      Y a = x := D.emb.injective ((layerUnique Z.U.high).2 _ _ _ (hy a) e)
  have off (a) (hz : a ∉ N u G.h) : Y a = core A a := by
    have big : G.h ≤ distSlope u G.h a := le_of_not_gt fun lt => hz
      (chart G.face.pos (lt.le.trans (by linarith [G.face.pos] : G.h ≤ 3*G.h))).2.2.2.2
    apply unique
    rw [G.face.far M size big,G.unchanged a hz,G.initial,ha]
    exact Z.carried _
  have axis (t : unitInterval) :
      G.K (u,if t.val ≤ 1/2 then -1*(1-2*t.val) else 2*t.val-1) = G.path t := by
    split
    · rw [show -1*(1-2*t.val) = 2*t.val-1 by ring]
      exact G.axis_eq _
    exact G.axis_eq _
  have cf : Continuous (Flat.image (L := L) M 1) :=
    (M.smooth v.val).continuous.comp (continuous_const.prodMk L.continuous)
  suffices ∃ (f : C(S q,D.M)) (H : C(unitInterval × S q,D.M)),
      BandPinchSpec.Model A B u v L (G.path.trans (G.Q v).symm) G.h f ∧
      (∀ a, H (0,a) = Y a) ∧ (∀ a, H (1,a) = f a) ∧
      (∀ t a, a ∉ N u G.h → H (t,a) = core A a) ∧
      ∀ t, ∃ s, H (t,u) = G.Q (opposite v) s by
    obtain ⟨f,H,m,h0,h1,fix,_⟩ := this
    exact ⟨f,H,m,fun a => by rw [h0]; exact hy a,h1,fix⟩
  refine (LayerCapComparison.compare hq hr A B Y cy u v (opposite v) L G.h
    G.face.pos G.face.align rfl G.η G.d₀ G.face.depth G.P G.cont G.path G.Q G.paths
    (-1) G.τ G.b (by norm_num) G.near G.speed G.K G.e (Flat.image (L := L) M 1)
    G.ck G.ce cf G.start axis G.high (Flat.center M L) off ?_).2
  intro a p hp ea
  have same (small : ‖p‖ ≤ 3*G.h) (large : G.h ≤ ‖p‖) : Y a = G.K (a,G.e a) := by
    apply unique
    rw [G.face.far M size (by rwa [distance G.face.pos hp ea small])]
    exact G.graph a ⟨p,hp,small,ea⟩
  refine ⟨fun h => ?_,fun h => same (by linarith [h.2,G.face.pos]) h.1,
    fun h => G.outer a p hp ea h.ge,fun h => ?_,fun h => ?_⟩
  · rw [same h.2 (by linarith [h.1,G.face.pos]),G.outer a p hp ea h.1]
    exact (G.start a ⟨p,hp,h.2,ea⟩).1
  · have eq : Flat.image (L := L) M 1 p = v.val + L p :=
      M.outside _ _ _ (by rw [L.norm_map,h]; exact M.rim.le.trans size.le)
    obtain ⟨lt,m⟩ := G.join a p hp ea h
    exact ⟨lt,eq,by rw [eq]; exact m⟩
  · obtain ⟨w,ew,s,es,rel⟩ := G.endInside M a p hp ea h
    exact ⟨G.face.positive M hp,w,ew,s,es,unique _ _ rel⟩

theorem finish (hq : 2 ≤ q) (hr : 2 ≤ r) (dim : q+(r+1) = d) (hd : 5 ≤ d)
    (target : Z.U.nextFeet.Nonempty) (ha : Represents (W := W) D A Z.early)
    (X : S q) (angle : ⟪u.val,X.val⟫_ℝ < 0) :
    ∃ (f : C(S q,D.M)) (H : C(unitInterval × S q,D.M)),
      BandPinchSpec.Model A B u v L (G.path.trans (G.Q v).symm) G.h f ∧
      (∀ a, H (1,a) = f a) ∧ (∀ t, H (t,X) = core A X) ∧
      ∃ I : Isotopy J Z.U.c, Supported I ∅ ∧
        ∀ a : S q, ∃ x : level J.h Z.U.c, x.val = axis Z.late ((sphereChange q).hom.map a) ∧
          Z.U.upper (D.inc (H (0,a))) (I.move (x,1)).val := by
  obtain ⟨M,small⟩ := window v (opposite v) G.face.depth.1 G.face.depth.2
    (sq_pos_of_pos G.face.pos)
  obtain ⟨f,H,m,h0,h1,fix⟩ := G.compare M hq hr small ha
  have outside : X ∉ N u G.h := by
    rintro ⟨p,hp,_,eq⟩
    exact angle.not_ge (recover hp eq).1.le
  obtain ⟨I,supp,move⟩ := LayerSweepExtension.extend Z hq hr dim hd target
    G.face.U (G.face.turn M) G.face.stage (G.face.smoothStage M small)
    (fun s => (G.face.first M s).symm)
  refine ⟨f,H,m,h1,fun t => fix t X outside,I,supp,fun a =>
    ⟨⟨G.face.U (0,a),G.face.stage.atLevel _⟩,G.initial a,?_⟩⟩
  rw [move]
  exact h0 a

end Rail

/-- Only the first displacement through the exterior tube remains to be
constructed. The cap sweep, comparison and supported framing follow above. -/
def Build (W : Window J q (r+1)) (F : Sheet R (r+2) q) (D : Model J W.b) :=
  ∀ (Z : Spanning W F) (T : Sheet R (q+1) (r+1)), T ∈ Z.U.nextFeet →
  ∀ (A B : Datum D.M q r), Represents (W := W) D A Z.early →
    range (D.inc ∘ A.a) ⊆ range Z.early →
    Represents (W := W) D B T → range (D.inc ∘ B.a) ⊆ range T →
    ∀ (u v : S q) (L : BandPinch.Orth q), L u.val = v.val →
    ∀ δ : Path (core A u) (core B v), Nonempty (Rail Z D A B u v L δ)

theorem patch (hq : 2 ≤ q) (hr : 2 ≤ r) (dim : q+(r+1) = d) (hd : 5 ≤ d)
    (build : Build W F D) : PatchMove W F D := by
  intro Z T ht A B ha sa hb sb X u angle L lu δ
  obtain ⟨G⟩ := build Z T ht A B ha sa hb sb u (opposite (opposite u)) L
    (by simp [opposite,lu]) δ
  obtain ⟨f,H,m,h1,fix,rest⟩ := G.finish hq hr dim hd ⟨T,ht⟩ ha X angle.2
  exact ⟨_,_,f,H,G.based,G.face.pos,m,h1,fix,rest⟩


/- The time parameter on the axis runs from -1 to 1. On the inner
disk stop exactly at the tangent plane to the target parallel sphere. -/
namespace Stop
variable {b τ : ℝ}

def height (d₀ b x : ℝ) := 1 - (1+d₀) * (Real.sqrt (1+x^2) - 1) / b

def weight (h x : ℝ) := Real.smoothTransition ((4*h^2-x^2)/(3*h^2))

def endAt (d₀ b h : ℝ) (u a : S q) :=
  let x := distSlope u h a
  (-1) + weight h x * (height d₀ b x + 1)

lemma low (hh : 0 < h) {x : ℝ} (hx : 0 ≤ x) (le : x ≤ h) : weight h x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  exact (one_le_div (by positivity : 0 < 3*h^2)).mpr (by nlinarith)

lemma high {x : ℝ} (hh : 0 < h) (le : 2*h ≤ x) : weight h x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

lemma ceiling (hd : 0 < d₀) (hb : 0 < b) (x : ℝ) : height d₀ b x ≤ 1 := by
  have h : 1 ≤ Real.sqrt (1+x^2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg x]
  exact sub_le_self _ (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h)) hb.le)

lemma reachable (d₀ b : ℝ) (ht : τ < 1) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x : ℝ, 0 ≤ x → x ≤ 3*h → τ < height d₀ b x := by
  have ct : Continuous (height d₀ b) := by unfold height; fun_prop
  have m := ct.continuousAt (x := 0) |>.eventually
    (lt_mem_nhds (show τ < height d₀ b 0 by simpa [height] using ht))
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp m
  filter_upwards [Ioo_mem_nhdsGT (show 0 < ε/3 by positivity)] with h hh x hx lx
  exact sub (mem_ball_zero_iff.mpr (by rw [Real.norm_of_nonneg hx]; linarith [hh.2]))

lemma range_end {a : S q}
    (reach : -1 ≤ height d₀ b (distSlope u h a)) :
    endAt d₀ b h u a ∈ Icc (-1) (height d₀ b (distSlope u h a)) := by
  have hw : weight h (distSlope u h a) ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have p := show 0 ≤ height d₀ b (distSlope u h a) + 1 by linarith
  unfold endAt
  dsimp only
  exact ⟨le_add_of_nonneg_right (mul_nonneg hw.1 p),
    by linarith [mul_le_of_le_one_left p hw.2]⟩

lemma cont (d₀ b : ℝ) (u : S q) (hh : 0 < h) : Continuous (endAt d₀ b h u) := by
  have c : Continuous (distSlope u h) :=
    (BandPinch.radiusCont u (by linarith : 0 < 2*h)).mul continuous_const
  have ch : Continuous (height d₀ b) := by unfold height; fun_prop
  have cw : Continuous (weight h) := by unfold weight; fun_prop
  exact continuous_const.add ((cw.comp c).mul ((ch.comp c).add continuous_const))

lemma plot (d₀ b : ℝ) (hh : 0 < h) {n : ℕ} {s : Set (Euclidean n)}
    {o : s} {g : s → S q} (hg : Plot (fun x => (g x).val) o)
    (inside : ∀ᶠ x in 𝓝 o, distSlope u h (g x) ≤ 3*h) :
    Plot (endAt d₀ b h u ∘ g) o := by
  let f (p : V (q+1)) := -1 + Real.smoothTransition ((4*h^2-‖p‖^2)/(3*h^2)) *
    ((1 - (1+d₀)*(Real.sqrt (1+‖p‖^2)-1)/b) + 1)
  have sq : ContDiff ℝ ∞ (fun p : V (q+1) => ‖p‖^2) := contDiff_id.norm_sq (𝕜 := ℝ)
  have root := (contDiff_const (c := (1:ℝ)) |>.add sq).sqrt (fun x => by
    positivity)
  have df : ContDiff ℝ ∞ f := by
    unfold f
    exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub sq).div_const _)).mul
        ((contDiff_const.sub ((contDiff_const.mul (root.sub contDiff_const)).div_const _)).add
        contDiff_const))
  have ps : Plot (fun x => read u (g x)) o :=
    Rounding.plot_comp_near hg (proj_regular u (chart hh inside.self_of_nhds).1) EventuallyEq.rfl
  apply ps.comp isOpen_univ trivial df.contDiffOn
  filter_upwards [inside] with x hx
  simp only [Function.comp_apply,f,(chart hh hx).2.2.2.1,endAt,weight,height]

end Stop


/-- A parametrized embedded strip in the late level. Its bottom edge
is the old sphere patch and its interior misses the rest of that sphere. -/
structure Strip (J : Height R) (c : ℝ) (u : S q) (h : ℝ) where
  pos : 0 < h
  old : S q → R.W.X
  marked : Embedded J c (ambient Subtype.val) old
  k : S q × ℝ → R.W.X
  start : ∀ a ∈ N u h, k (a,-1) = old a
  meet : ∀ a ∈ N u h, ∀ t ∈ Icc (-1:ℝ) 1, ∀ x, k (a,t) = old x → a = x
  inside : ∀ z ∈ N u h ×ˢ Icc (-1:ℝ) 1, k z ∈ level J.h c
  cont : ContinuousOn k (N u h ×ˢ Icc (-1:ℝ) 1)
  inj : InjOn k (N u h ×ˢ Icc (-1:ℝ) 1)
  tests : ∀ {n : ℕ} {s : Set (Euclidean n)} {o : s} (g : s → S q) (a : s → ℝ),
    ContinuousAt g o → ContinuousAt a o →
    (∀ᶠ x in 𝓝 o, (g x,a x) ∈ N u h ×ˢ Icc (-1:ℝ) 1) →
    ((Plot (fun x => (g x).val) o ∧ Plot a o) ↔
      charts R.W.smooth s (fun x => k (g x,a x)) o)

namespace Strip
variable {b : ℝ} (C : Strip J c u h)
  (he : ∀ a ∈ N u h, Stop.endAt d₀ b h u a ∈ Icc (-1:ℝ) 1)

def time (d₀ b h : ℝ) (u : S q) (z : unitInterval × S q) :=
  -1 + z.1.val * (Stop.endAt d₀ b h u z.2 + 1)

open scoped Classical in
def move (d₀ b : ℝ) (z : unitInterval × S q) :=
  if z.2 ∈ N u h then C.k (z.2,time d₀ b h u z) else C.old z.2

lemma onStrip (d₀ b : ℝ) (t : unitInterval) {a} (ha : a ∈ N u h) :
    C.move d₀ b (t,a) = C.k (a,time d₀ b h u (t,a)) := by
  rw [move,ite_eq_left ha]

lemma offStrip (d₀ b : ℝ) (t : unitInterval) {a} (ha : a ∉ N u h) :
    C.move d₀ b (t,a) = C.old a := by rw [move,ite_eq_right ha]

lemma initial (d₀ b : ℝ) (a) : C.move d₀ b (0,a) = C.old a := by
  by_cases ha : a ∈ N u h
  · rw [C.onStrip _ _ _ ha,show time d₀ b h u (0,a) = -1 by simp [time],C.start _ ha]
  exact C.offStrip _ _ _ ha

lemma last (d₀ b : ℝ) {a} (ha : a ∈ N u h) :
    C.move d₀ b (1,a) = C.k (a,Stop.endAt d₀ b h u a) := by
  rw [C.onStrip _ _ _ ha]
  congr 2
  simp only [time,show (1 : unitInterval).val = (1:ℝ) from rfl,one_mul]
  ring

include he in
lemma valid (z : unitInterval × S q) (ha : z.2 ∈ N u h) :
    (z.2,time d₀ b h u z) ∈ N u h ×ˢ Icc (-1:ℝ) 1 := by
  obtain ⟨lo,hi⟩ := he _ ha
  have p := show 0 ≤ Stop.endAt d₀ b h u z.2 + 1 by linarith
  refine ⟨ha,le_add_of_nonneg_right (mul_nonneg z.1.property.1 p),?_⟩
  change -1 + z.1.val * (Stop.endAt d₀ b h u z.2 + 1) ≤ 1
  linarith [mul_le_of_le_one_left p z.1.property.2]

include he in
lemma one (t : unitInterval) : Function.Injective (fun a => C.move d₀ b (t,a)) := by
  intro a x eq
  change C.move d₀ b (t,a) = C.move d₀ b (t,x) at eq
  by_cases ha : a ∈ N u h
  · rw [C.onStrip _ _ _ ha] at eq
    by_cases hx : x ∈ N u h
    · rw [C.onStrip _ _ _ hx] at eq
      exact congrArg Prod.fst (C.inj (valid he (t,a) ha) (valid he (t,x) hx) eq)
    rw [C.offStrip _ _ _ hx] at eq
    exact C.meet _ ha _ (valid he (t,a) ha).2 x eq
  rw [C.offStrip _ _ _ ha] at eq
  by_cases hx : x ∈ N u h
  · rw [C.onStrip _ _ _ hx] at eq
    exact (C.meet _ hx _ (valid he (t,x) hx).2 a eq.symm).symm
  rw [C.offStrip _ _ _ hx] at eq
  exact C.marked.1.injective eq

lemma branches (d₀ b : ℝ) (a : S q) :
    (∀ᶠ x in 𝓝 a, ∀ t, C.move d₀ b (t,x) = C.old x) ∨
    ∀ᶠ x in 𝓝 a, distSlope u h x ≤ 3*h := by
  have ct : Continuous (distSlope u h) :=
    (BandPinch.radiusCont u (by linarith [C.pos] : 0 < 2*h)).mul continuous_const
  rcases lt_or_ge (distSlope u h a) (3*h) with lt|ge
  · exact .inr ((ct.continuousAt.eventually (gt_mem_nhds lt)).mono fun _ hx => le_of_lt hx)
  have big : 2*h < distSlope u h a := by linarith [C.pos]
  left
  filter_upwards [ct.continuousAt.eventually (lt_mem_nhds big)] with x hx t
  by_cases m : x ∈ N u h
  · have e : time d₀ b h u (t,x) = -1 := by
      simp [time,Stop.endAt,Stop.high C.pos (le_of_lt hx)]
    rw [C.onStrip _ _ _ m,e,C.start _ m]
  exact C.offStrip _ _ _ m

include he in
lemma graphCont : Continuous (C.move d₀ b) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,a⟩
  rcases C.branches d₀ b a with off|near
  · apply (C.marked.1.continuous.comp continuous_snd).continuousAt.congr
    filter_upwards [continuousAt_snd.eventually off] with z hz
    exact (hz z.1).symm
  let f := fun z : unitInterval × S q => (z.2,time d₀ b h u z)
  have cf : Continuous f := continuous_snd.prodMk (continuous_const.add
    (continuous_fst.subtype_val.mul (((Stop.cont d₀ b u C.pos).comp continuous_snd).add
      continuous_const)))
  have ev : ∀ᶠ z : unitInterval × S q in 𝓝 (t,a), z.2 ∈ N u h :=
    (continuousAt_snd.eventually near).mono fun _ hz => (chart C.pos hz).2.2.2.2
  have fl : Tendsto f (𝓝 (t,a)) (𝓝[N u h ×ˢ Icc (-1:ℝ) 1] (f (t,a))) :=
    tendsto_nhdsWithin_iff.mpr ⟨cf.continuousAt,ev.mono fun z hz => valid he z hz⟩
  have cc : ContinuousAt (C.k ∘ f) (t,a) :=
    (C.cont _ (valid he (t,a) ev.self_of_nhds)).tendsto.comp fl
  exact cc.congr (ev.mono fun z hz => (C.onStrip _ _ _ hz).symm)

include he in
lemma stage : LayerSweepExtension.Stage J c (C.move d₀ b) := by
  refine ⟨?_,C.graphCont he,C.one he,?_⟩
  · rintro ⟨t,a⟩
    by_cases ha : a ∈ N u h
    · rw [C.onStrip _ _ _ ha]
      exact C.inside _ (valid he (t,a) ha)
    rw [C.offStrip _ _ _ ha]
    exact C.marked.2.1 (mem_range_self a)
  intro n s o g hg
  rcases C.branches d₀ b (g o) with off|near
  · have test (f : s → unitInterval) :
        Plot (fun x => (g x).val) o ↔ charts R.W.smooth s (fun x => C.move d₀ b (f x,g x)) o :=
      (C.marked.2.2 _ n s g o rfl).trans (DGlue.chartsCongr R.W.smooth
        ((hg.eventually off).mono fun x hx => (hx (f x)).symm))
    exact ⟨fun f _ ha => (test f).mp ha,fun t h => (test (fun _ => t)).mpr h⟩
  have ev := hg.eventually near
  let T (f : s → unitInterval) := fun x => time d₀ b h u (f x,g x)
  have test (f : s → unitInterval) (ct : ContinuousAt (T f) o) :
      (Plot (fun x => (g x).val) o ∧ Plot (T f) o) ↔
        charts R.W.smooth s (fun x => C.move d₀ b (f x,g x)) o := by
    have inside := ev.mono fun x hx => (chart C.pos hx).2.2.2.2
    refine (C.tests g (T f) hg ct (inside.mono fun x hx => valid he (f x,g x) hx)).trans
      (DGlue.chartsCongr R.W.smooth ?_)
    exact inside.mono fun x hx => (C.onStrip _ _ _ hx).symm
  have timeCont (f : s → unitInterval) (hf : ContinuousAt (fun x => (f x).val) o) :
      ContinuousAt (T f) o :=
    continuousAt_const.add (hf.mul (((Stop.cont d₀ b u C.pos).continuousAt.comp hg).add
      continuousAt_const))
  refine ⟨?_,fun t h => ((test (fun _ => t) (timeCont _ continuousAt_const)).mpr h).1⟩
  intro f hf ha
  have ft : Plot (fun x => (f x).val) o := hf
  have pe := Stop.plot d₀ b C.pos ha ev
  refine (test f (timeCont f ft.cont)).mp ⟨ha,?_⟩
  exact (ft.pair pe).comp isOpen_univ trivial
    (H := fun z : ℝ × ℝ => -1 + z.1 * (z.2 + 1)) (by fun_prop) EventuallyEq.rfl

end Strip


/-- The input before any rounding. The strip reaches a radial chart,
and its earlier portion is clear of the smaller disk used in the sweep. -/
structure Join (Z : Spanning W F) (D : Model J W.b) (A B : Datum D.M q r)
    (u v : S q) (L : BandPinch.Orth q) (δ : Path (core A u) (core B v)) where
  h : ℝ
  η : ℝ
  d₀ : ℝ
  depth : d₀ ∈ Ioo (0:ℝ) η
  align : L u.val = v.val
  Y : Face J Z.U.c q η
  C : Strip J Z.U.c u h
  initial : ∀ a, C.old a = axis Z.late ((sphereChange q).hom.map a)
  apart : ∀ x, ‖x‖ < 1+η → ∀ a, Y.disk x ≠ C.old a
  P : S q × Ioo (0:ℝ) η → D.M
  cont : Continuous P
  radial : ∀ w (s : Ioo (0:ℝ) η), Z.U.upper (D.inc (P (w,s)))
    (Y.disk ((1+s.val) • w.val))
  path : Path (core A u) (P (v,⟨d₀,depth⟩))
  Q : ∀ w, Path (core B w) (P (w,⟨d₀,depth⟩))
  paths : Continuous (fun a : S q × unitInterval => Q a.1 a.2)
  based : (path.trans (Q v).symm).Homotopic δ
  τ : ℝ
  b : ℝ
  near : τ ∈ Ioo (0:ℝ) 1
  speed : 0 < b
  K : S q × ℝ → D.M
  ck : ContinuousOn K (N u h ×ˢ Icc (-1) 1)
  start : ∀ a ∈ N u h, K (a,-1) = core A a
  axis_eq : ∀ t : unitInterval, K (u,2*t.val-1) = path t
  graph : ∀ a ∈ N u h, ∀ t ∈ Icc (-1:ℝ) 1, Z.U.upper (D.inc (K (a,t))) (C.k (a,t))
  high : ∀ a ∈ N u h, ∀ t ∈ Ioc τ 1, ∃ w : S q, w.val = L a.val ∧
    ∃ s : Ioo (0:ℝ) η, s.val = d₀+b*(1-t) ∧ K (a,t) = P (w,s)
  reach : ∀ x : ℝ, 0 ≤ x → x ≤ 3*h → τ < Stop.height d₀ b x
  margin : ℝ
  room : 1 + d₀ < margin ∧ margin < 1 + η
  fit : (1+d₀) * Real.sqrt (1+h^2) ≤ margin
  clear : ∀ a ∈ N u h, ∀ t ∈ Icc (-1:ℝ) τ, ∀ x, ‖x‖ ≤ margin → Y.disk x ≠ C.k (a,t)

namespace Join
variable {Z : Spanning W F} {A B : Datum D.M q r} {δ : Path (core A u) (core B v)}
  (G : Join Z D A B u v L δ)

abbrev e := Stop.endAt G.d₀ G.b G.h u
abbrev stop (a : S q) := Stop.height G.d₀ G.b (distSlope u G.h a)

lemma dp : 0 < 1+G.d₀ := by linarith [G.depth.1]

lemma timing (a) (ha : a ∈ N u G.h) :
    G.τ < G.stop a ∧ G.stop a ≤ 1 ∧ G.e a ∈ Icc (-1:ℝ) (G.stop a) := by
  obtain ⟨p,hp,le,eq⟩ := ha
  have gt : G.τ < G.stop a := by
    unfold stop
    rw [distance G.C.pos hp eq le]
    exact G.reach _ (norm_nonneg _) le
  exact ⟨gt,Stop.ceiling G.depth.1 G.speed _,Stop.range_end (by
    change -1 ≤ G.stop a
    linarith [G.near.1])⟩

lemma times (a) (ha : a ∈ N u G.h) : G.e a ∈ Icc (-1:ℝ) 1 :=
  let t := G.timing a ha
  ⟨t.2.2.1,t.2.2.2.trans t.2.1⟩

lemma dist_eq (a) (ha : a ∈ N u G.h) :
    distSlope u G.h a = ‖read u a‖ := by
  obtain ⟨p,hp,le,eq⟩ := ha
  rw [distance G.C.pos hp eq le,(recover hp eq).2]

lemma tip (a : S q) (ha : a ∈ N u G.h) {t : ℝ} (ht : t ∈ Ioc G.τ 1) :
    G.C.k (a,t) = G.Y.disk ((1+(G.d₀+G.b*(1-t))) • L a.val) ∧
      1+(G.d₀+G.b*(1-t)) < 1+G.η := by
  obtain ⟨w,ew,s,hs,e⟩ := G.high a ha t ht
  have pass := G.graph a ha t ⟨by linarith [G.near.1,ht.1],ht.2⟩
  rw [e] at pass
  have rel := (layerUnique Z.U.high).1 _ _ _ pass (G.radial w s)
  rw [← hs,← ew]
  exact ⟨rel,by linarith [s.property.2]⟩

lemma formula (x : ℝ) :
    1+(G.d₀+G.b*(1-Stop.height G.d₀ G.b x)) =
      (1+G.d₀)*Real.sqrt (1+x^2) := by
  unfold Stop.height
  rw [sub_sub_cancel,mul_div_cancel₀ _ G.speed.ne']
  ring

include G in
lemma flatNorm {p} (hp : ⟪u.val,p⟫_ℝ = 0) : ‖v.val + L p‖ = Real.sqrt (1+‖p‖^2) := by
  have hv : ⟪v.val,L p⟫_ℝ = 0 := by rw [← G.align,L.inner_map_map,hp]
  rw [← Real.sqrt_sq (norm_nonneg (v.val + L p)),Profile.flat_norm (BandPinch.unitNorm v) hv,
    L.norm_map]

lemma small {p} (hp : ⟪u.val,p⟫_ℝ = 0) (le : ‖p‖ ≤ G.h) :
    (1+G.d₀)*‖v.val+L p‖ ≤ G.margin := by
  rw [G.flatNorm hp]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (by nlinarith [norm_nonneg p] : 1+‖p‖^2 ≤ 1+G.h^2)) G.dp.le).trans G.fit

lemma middle {a : S q} {p} (hp : ⟪u.val,p⟫_ℝ = 0) (eq : a.val = ξ u p) (le : ‖p‖ ≤ G.h) :
    G.τ < G.e a ∧ 1+(G.d₀+G.b*(1-G.e a)) = (1+G.d₀)*‖v.val+L p‖ := by
  have m := le.trans (show G.h ≤ 3*G.h by linarith [G.C.pos])
  have te : G.e a = Stop.height G.d₀ G.b ‖p‖ := by
    unfold e Stop.endAt
    rw [distance G.C.pos hp eq m]
    dsimp only
    rw [Stop.low G.C.pos (norm_nonneg _) le]
    ring
  rw [te,G.formula,G.flatNorm hp]
  exact ⟨G.reach _ (norm_nonneg _) m,rfl⟩

abbrev alongStrip := G.C.move G.d₀ G.b

lemma plane (a : S q) (p) (hp : ⟪u.val,p⟫_ℝ = 0) (eq : a.val = ξ u p) (le : ‖p‖ ≤ G.h) :
    G.alongStrip (1,a) = G.Y.disk ((1+G.d₀) • (v.val + L p)) := by
  have ha : a ∈ N u G.h := ⟨p,hp,by linarith [G.C.pos],eq⟩
  obtain ⟨gt,e⟩ := G.middle hp eq le
  have w := (G.tip a ha ⟨gt,(G.times a ha).2⟩).1
  have norm : ‖u.val + p‖ = ‖v.val + L p‖ := by
    rw [← L.norm_map (u.val+p),map_add,G.align]
  unfold alongStrip
  rw [G.C.last _ _ ha]
  change G.C.k (a,G.e a) = _
  rw [w,e,eq,ξ,NormedSpace.normalize,map_smul,map_add,G.align,norm,
    mul_smul,smul_inv_smul₀]
  rw [G.flatNorm hp]
  positivity

lemma safe (a : S q) (ha : G.h < distSlope u G.h a)
    (p) (hp : ⟪u.val,p⟫_ℝ = 0) (le : ‖p‖ ≤ G.h)
    (x : V (q+1)) (hx : ‖x‖ ≤ (1+G.d₀)*‖v.val+L p‖) :
    G.Y.disk x ≠ G.alongStrip (1,a) := by
  have small := hx.trans (G.small hp le)
  unfold alongStrip
  by_cases hz : a ∈ N u G.h
  · rw [G.C.last _ _ hz]
    change G.Y.disk x ≠ G.C.k (a,G.e a)
    rcases le_or_gt (G.e a) G.τ with t|t
    · exact G.clear a hz _ ⟨(G.times _ hz).1,t⟩ x small
    obtain ⟨m,sz⟩ := G.tip a hz ⟨t,(G.times _ hz).2⟩
    have pos : 0 < 1+(G.d₀+G.b*(1-G.e a)) := by
      have := G.dp
      linarith [mul_nonneg G.speed.le (sub_nonneg.mpr (G.times _ hz).2)]
    have norm : ‖(1+(G.d₀+G.b*(1-G.e a))) • L a.val‖ = 1+(G.d₀+G.b*(1-G.e a)) := by
      rw [norm_smul,Real.norm_of_nonneg pos.le,L.norm_map,BandPinch.unitNorm,mul_one]
    rw [m]
    intro e
    have eq := G.Y.inj (small.trans_lt G.room.2) (norm.trans_lt sz) e
    rw [eq,norm,G.flatNorm hp] at hx
    have lt : Real.sqrt (1+‖p‖^2) < Real.sqrt (1+(distSlope u G.h a)^2) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith [norm_nonneg p])
    have bad := mul_lt_mul_of_pos_left lt G.dp
    rw [← G.formula (distSlope u G.h a)] at bad
    change (1+G.d₀)*Real.sqrt (1+‖p‖^2) < 1+(G.d₀+G.b*(1-G.stop a)) at bad
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left (G.timing _ hz).2.2.2 1) G.speed.le]
  rw [G.C.offStrip _ _ _ hz]
  exact G.apart _ (small.trans_lt G.room.2) _

def face : Flat J Z.U.c u v L G.h G.d₀ G.η where
  Y := G.Y
  U := G.alongStrip
  stage := G.C.stage G.times
  pos := G.C.pos
  depth := G.depth
  align := G.align
  size := fun _ hp le => (G.small hp le).trans_lt G.room.2
  flat := G.plane
  clear := G.safe

def rail : Rail Z D A B u v L δ where
  h := G.h
  η := G.η
  d₀ := G.d₀
  face := G.face
  initial a := (G.C.initial _ _ a).trans (G.initial a)
  P := G.P
  cont := G.cont
  radial := G.radial
  path := G.path
  Q := G.Q
  paths := G.paths
  based := G.based
  τ := G.τ
  b := G.b
  near := G.near
  speed := G.speed
  K := G.K
  e := G.e
  ck := G.ck
  ce := Stop.cont _ _ _ G.C.pos
  start := fun a ha => ⟨G.start a ha,G.times a ha⟩
  axis_eq := G.axis_eq
  high := G.high
  unchanged := fun a ha => (G.C.offStrip _ _ _ ha).trans (G.C.initial _ _ a).symm
  graph := by
    intro a ha
    change Z.U.upper _ (G.C.move G.d₀ G.b (1,a))
    rw [G.C.last _ _ ha]
    exact G.graph _ ha _ (G.times _ ha)
  outer := by
    intro a p hp eq ge
    by_cases h : ‖p‖ ≤ 3*G.h
    · simp [e,Stop.endAt,distance G.C.pos hp eq h,Stop.high G.C.pos ge]
    have big : 2*G.h ≤ distSlope u G.h a := by
      by_contra! lt
      have e := (chart G.C.pos (lt.le.trans (by linarith [G.C.pos] : 2*G.h ≤ 3*G.h))).2.2.2.1
      rw [(recover hp eq).2] at e
      linarith
    simp [e,Stop.endAt,Stop.high G.C.pos big]
  join := by
    intro a p hp eq norm
    obtain ⟨lt,e⟩ := G.middle hp eq norm.le
    exact ⟨lt,by linarith⟩

end Join

def Joins (W : Window J q (r+1)) (F : Sheet R (r+2) q) (D : Model J W.b) :=
  ∀ (Z : Spanning W F) (T : Sheet R (q+1) (r+1)), T ∈ Z.U.nextFeet →
  ∀ (A B : Datum D.M q r), Represents (W := W) D A Z.early →
    range (D.inc ∘ A.a) ⊆ range Z.early →
    Represents (W := W) D B T → range (D.inc ∘ B.a) ⊆ range T →
    ∀ (u v : S q) (L : BandPinch.Orth q), L u.val = v.val →
    ∀ δ : Path (core A u) (core B v), Nonempty (Join Z D A B u v L δ)

theorem spanOfJoins
    (joins : ∀ {d q r : ℕ} {R : Region.{0} d} {J : Height R}
      (W : Window J q (r+1)) (F : Sheet R (r+2) q) (D : Model J W.b),
      5 ≤ d → 2 ≤ q → 2 ≤ r → q+(r+1) = d → Joins W F D) : spanType := by
  apply spanOfPatches
  intro d q r R J W F D hd hq hr dim
  apply patch hq hr (by omega) (by omega)
  intro Z T ht A B ha sa hb sb u v L lu δ
  exact (joins W F D (by omega) hq hr (by omega) Z T ht A B ha sa hb sb u v L lu δ).map
    Join.rail


open QuadraticData SideMorse.Simultaneous.Avoidance

/-- Keep the angular chart as well as its distinguished disk. This lets
the radial end of the corridor use all the transverse directions. -/
structure Shell (Z : Spanning W F) (D : Model J W.b) (B : Datum D.M q r) where
  G : Sheet R (r+1) (q+1)
  member : G ∈ Z.U.nextFaces
  C : Extended J Z.U.c G
  z : HandleData.Sphere (r+1)
  apart : ∀ p, (C.chart p).val ∉ range Z.late ∧
    ∀ Y ∈ Z.U.nextFaces, Y ≠ G → (C.chart p).val ∉ range Y
  depth : ℝ
  pos : 0 < depth
  fit : 1+depth < C.radius
  H : ContinuousMap (unitInterval × S q) D.M
  start : ∀ w, H (0,w) = core B w
  finish : ∀ w, ∃ p : Tube (r+1) (q+1) C.radius, p.1 = z ∧
    p.2.val = (1+depth) • w.val ∧ Z.U.upper (D.inc (H (1,w))) (C.chart p).val

namespace Shell

variable {Z : Spanning W F} {A B : Datum D.M q r}

theorem exists_shell {T} (ht : T ∈ Z.U.nextFeet) (hb : Represents (W := W) D B T)
    (z : HandleData.Sphere (r+1)) : Nonempty (Shell Z D B) := by
  obtain ⟨Y⟩ := Seam.parallel Z ht z
  obtain ⟨G,hg,C,z,h,hh,fit,clear,coord⟩ := Y.frame
  obtain ⟨H,h0,h1⟩ := Y.radial D hb
  refine ⟨⟨G,hg,C,z,clear,h,hh,fit,H,h0,?_⟩⟩
  intro w
  let s := (sphereChange q).hom.map w
  obtain ⟨p,hp,e,eq⟩ := coord ⟨s.val,s.property.le⟩
  exact ⟨p,hp,e,by rw [h1,← eq]; exact Y.boundary s⟩

variable (Y : Shell Z D B)

abbrev width := Y.C.radius - 1
lemma radius : 1 + Y.width = Y.C.radius := by unfold width; ring
lemma inside : Y.depth ∈ Ioo (0:ℝ) Y.width :=
  ⟨Y.pos,by unfold width; linarith [Y.fit]⟩

def clip (x : V (q+1)) : Metric.ball (0 : V (q+1)) Y.C.radius :=
  if h : ‖x‖ < Y.C.radius then ⟨x,mem_ball_zero_iff.mpr h⟩
  else ⟨0,Metric.mem_ball_self (zero_lt_one.trans Y.C.large)⟩

lemma clip_eq {x : V (q+1)} (h : ‖x‖ < Y.C.radius) : (Y.clip x).val = x := by
  rw [clip,dite_eq_left h]

lemma clip_near {x : V (q+1)} (h : ‖x‖ < Y.C.radius) :
    (fun a => (Y.clip a).val) =ᶠ[𝓝 x] id :=
  (continuous_norm.continuousAt.eventually (gt_mem_nhds h)).mono fun _ e => Y.clip_eq e

lemma clip_cont {x : V (q+1)} (h : ‖x‖ < Y.C.radius) : ContinuousAt Y.clip x :=
  IsInducing.subtypeVal.continuousAt_iff.mpr (continuousAt_id.congr (Y.clip_near h).symm)

def slice (z : HandleData.Sphere (r+1)) (x : V (q+1)) : R.W.X :=
  (Y.C.chart (z,Y.clip x)).val

lemma slice_cont {z : HandleData.Sphere (r+1)} {x : V (q+1)} (h : ‖x‖ < Y.C.radius) :
    ContinuousAt (fun p : HandleData.Sphere (r+1) × V (q+1) => Y.slice p.1 p.2) (z,x) := by
  have cc : ContinuousAt (Y.clip ∘ Prod.snd) (z,x) :=
    ContinuousAt.comp (x := (z,x)) (g := Y.clip) (f := Prod.snd) (Y.clip_cont h) continuousAt_snd
  exact
    continuous_subtype_val.continuousAt.comp (Y.C.product.1.continuous.continuousAt.comp
      (continuousAt_fst.prodMk cc))

lemma slice_inj {z z'} {x x' : V (q+1)} (h : ‖x‖ < Y.C.radius) (h' : ‖x'‖ < Y.C.radius)
    (eq : Y.slice z x = Y.slice z' x') : z = z' ∧ x = x' := by
  have e := Y.C.product.1.injective (Subtype.ext eq)
  exact ⟨congrArg Prod.fst e,(Y.clip_eq h).symm.trans
    ((congrArg (fun p => p.2.val) e).trans (Y.clip_eq h'))⟩

lemma tests {n : ℕ} {s : Set (Euclidean n)} {o : s} (a : s → HandleData.Sphere (r+1))
    (g : s → V (q+1)) (cg : ContinuousAt g o) (h : ‖g o‖ < Y.C.radius) :
    (Plot (fun x => (a x).val) o ∧ Plot g o ↔
      charts R.W.smooth s (fun x => Y.slice (a x) (g x)) o) := by
  have eq : (fun x => (Y.clip (g x)).val) =ᶠ[𝓝 o] g := cg.eventually (Y.clip_near h)
  refine Iff.trans ?_ (Y.C.product.2 _ n s (fun x => (a x,Y.clip (g x))) o rfl)
  constructor
  · rintro ⟨p,l⟩
    exact ⟨p,l.comp isOpen_univ trivial (H := id) contDiffOn_id eq.symm⟩
  rintro ⟨p,l⟩
  have pl : Plot (fun x => (Y.clip (g x)).val) o := l
  exact ⟨p,pl.comp isOpen_univ trivial (H := id) contDiffOn_id eq⟩

def face : Face J Z.U.c q Y.width where
  disk := Y.slice Y.z
  level_mem _ _ := (Y.C.chart _).property
  inj := by
    intro x hx y hy e
    exact (Y.slice_inj (lt_of_lt_of_eq hx Y.radius) (lt_of_lt_of_eq hy Y.radius) e).2
  cont x h := (Y.slice_cont (h.trans_eq Y.radius)).comp
    (continuousAt_const.prodMk continuousAt_id)
  tests := by
    intro n s o g cg h
    refine Iff.trans ?_ (Y.tests (fun _ => Y.z) g cg (h.trans_eq Y.radius))
    exact ⟨fun l => ⟨mapAmbient l (fun _ => Y.z.val) contDiff_const,l⟩,And.right⟩

lemma off_disk {z : HandleData.Sphere (r+1)} {x : V (q+1)} (h : ‖x‖ ∈ Ioo 1 Y.C.radius) :
    Y.slice z x ∉ range Y.G := by
  rintro ⟨p,hp⟩
  have e := Y.C.product.1.injective (Subtype.ext ((Y.C.onWall p).trans hp))
  have m : p.2.val = (Y.clip x).val := congrArg (fun a => a.2.val) e
  exact h.1.not_ge ((m.trans (Y.clip_eq h.2)) ▸ p.2.property : ‖x‖ ≤ 1)

lemma in_disk (z : HandleData.Sphere (r+1)) {x : V (q+1)} (h : ‖x‖ ≤ 1) :
    ¬ ∃ a, Z.U.upper a (Y.slice z x) := by
  have e : (z,Y.clip x) = includeWall Y.C.large (z,⟨x,h⟩) :=
    Prod.ext rfl (Subtype.ext (Y.clip_eq (h.trans_lt Y.C.large)))
  rw [slice,e,Y.C.onWall]
  exact (freeOutside Z.U.high Y.G Y.member _).2

lemma preimage (z : HandleData.Sphere (r+1)) {x : V (q+1)} (h : ‖x‖ ∈ Ioo 1 Y.C.radius) :
    ∃ a : D.M, Z.U.upper (D.inc a) (Y.slice z x) := by
  have m : Y.slice z x ∈ level J.h Z.U.c := (Y.C.chart _).property
  obtain ⟨a,ha⟩ := (freeCover Z.U.high _ m).resolve_right (by
    rintro ⟨T,ht,mem⟩
    by_cases e : T = Y.G
    · exact Y.off_disk h (e ▸ mem)
    exact (Y.apart _).2 T ht e mem)
  have ma : a ∈ range D.inc := by rw [D.image,← Z.thin.1]; exact (layerLevels Z.U.high _ _ ha).1
  obtain ⟨a,rfl⟩ := ma
  exact ⟨a,ha⟩


end Shell

namespace Graph
variable (Z : Spanning W F)

def Ext (D : Model J W.b) : Set D.M := {x | ∃ y, Z.U.upper (D.inc x) y}

lemma ext_iff (x : D.M) :
    x ∈ Ext Z D ↔ ∀ T ∈ Z.U.nextFeet, D.inc x ∉ range T := by
  constructor
  · rintro m T ht ⟨p,hp⟩
    exact (footOutside Z.U.high T ht p).2 (hp.symm ▸ m)
  intro h
  exact footCover Z.U.high (D.inc x)
    (by rw [Z.thin.1,← D.image]; exact mem_range_self x) h

lemma isOpen (D : Model J W.b) : IsOpen (Ext Z D) := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere (q+1)) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk (r+1)) := Surgery.Radial.ballCompact
  have e : Ext Z D = D.inc ⁻¹' (⋃ T ∈ Z.U.nextFeet, range T)ᶜ := by
    ext x
    rw [ext_iff]
    simp only [mem_preimage,mem_compl_iff,mem_iUnion,not_exists]
  rw [e]
  exact ((footFacts Z.U.high).1.isClosed_biUnion fun T ht =>
    (isCompact_range ((layerMarkings Z.U.high).1 T ht).1.continuous).isClosed).isOpen_compl.preimage
      D.inc.continuous

variable (D : Model J W.b)

def late (x : D.M) : R.W.X :=
  open scoped Classical in
  if h : x ∈ Ext Z D then (show ∃ y, Z.U.upper (D.inc x) y from h).choose else D.inc x

lemma rel {x : D.M} (h : x ∈ Ext Z D) : Z.U.upper (D.inc x) (late Z D x) := by
  rw [late,dite_eq_left h]
  exact (show ∃ y, Z.U.upper (D.inc x) y from h).choose_spec

lemma along {x : D.M} {y} (h : Z.U.upper (D.inc x) y) : late Z D x = y :=
  (layerUnique Z.U.high).1 _ _ _ (rel Z D ⟨_,h⟩) h

lemma emb : Embedded J Z.U.c (fun s p x => charts D.M.presentation s
      (Subtype.val ∘ p) x) ((Ext Z D).domRestrict (late Z D)) := by
  let f : Ext Z D → R.W.X := D.inc ∘ Subtype.val
  apply (throughEmbedded _ Z.U.high (f := f) (fun a => rel Z D a.property)).mp
  refine ⟨D.emb.comp IsEmbedding.subtypeVal,?_,fun z n s p o _ =>
    D.compare _ n s (Subtype.val ∘ p) o rfl⟩
  rintro _ ⟨x,rfl⟩
  exact (layerLevels Z.U.high _ _ (rel Z D x.property)).1

lemma cont {x : D.M} (h : x ∈ Ext Z D) : ContinuousAt (late Z D) x :=
  ((continuousOn_iff_continuous_domRestrict.mpr (emb Z D).1.continuous) x h).continuousAt
    ((isOpen Z D).mem_nhds h)

lemma inj : InjOn (late Z D) (Ext Z D) := by
  intro x hx y hy e
  exact congrArg Subtype.val ((emb Z D).1.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) e)

lemma tests {n : ℕ} {s : Set (Euclidean n)} {o : s}
    (f : s → D.M) (g : s → R.W.X) (h : ∀ᶠ x in 𝓝 o, Z.U.upper (D.inc (f x)) (g x)) :
    charts D.M.presentation s f o ↔ charts R.W.smooth s g o := by
  classical
  let u : s → Ext Z D := fun x => if a : Z.U.upper (D.inc (f x)) (g x)
    then ⟨f x,_,a⟩ else ⟨f o,_,h.self_of_nhds⟩
  have e : Subtype.val ∘ u =ᶠ[𝓝 o] f := by
    filter_upwards [h] with x hx
    simp [u,hx]
  have k : (Ext Z D).domRestrict (late Z D) ∘ u =ᶠ[𝓝 o] g := by
    filter_upwards [h,e] with x hx he
    change late Z D ((Subtype.val ∘ u) x) = g x
    rw [he,along Z D hx]
  exact (DGlue.chartsCongr D.M.presentation e.symm).trans
    (((emb Z D).2.2 _ n s u o rfl).trans (DGlue.chartsCongr R.W.smooth k))

end Graph

namespace Shell
variable {Z : Spanning W F} {A B : Datum D.M q r} (Y : Shell Z D B)

def back (z : HandleData.Sphere (r+1)) (x : V (q+1)) : D.M :=
  if h : ‖x‖ ∈ Ioo 1 Y.C.radius then (Y.preimage z h).choose
  else core B ⟨EuclideanSpace.single 0 (1:ℝ),mem_sphere_zero_iff_norm.mpr (by simp)⟩

lemma back_rel (z) {x : V (q+1)} (h : ‖x‖ ∈ Ioo 1 Y.C.radius) :
    Z.U.upper (D.inc (Y.back z x)) (Y.slice z x) := by
  rw [back,dite_eq_left h]
  exact (Y.preimage z h).choose_spec

lemma pull {X : Type} [TopologicalSpace X] {o : X}
    {a : X → HandleData.Sphere (r+1)} {g : X → V (q+1)}
    (ca : ContinuousAt a o) (cg : ContinuousAt g o) (h : ‖g o‖ ∈ Ioo 1 Y.C.radius) :
    ContinuousAt (fun x => Y.back (a x) (g x)) o := by
  let L := fun x => Y.slice (a x) (g x)
  have ct : ContinuousAt L o := (Y.slice_cont (z := a o) h.2).comp (x := o) (f := fun x => (a x,g x)) (ca.prodMk cg)
  let f := fun x => D.inc (Y.back (a x) (g x))
  let U := {x | ‖g x‖ ∈ Ioo (1:ℝ) Y.C.radius}
  have m : U ∈ 𝓝 o := cg.norm.preimage_mem_nhds (isOpen_Ioo.mem_nhds h)
  apply D.emb.isInducing.continuousAt_iff.mpr
  let l := comap (Subtype.val : U → X) (𝓝 o)
  have tv : Tendsto (Subtype.val : U → X) l (𝓝 o) := tendsto_comap
  have hw := Seam.regular Z.U.high (Y.back_rel (a o) h) (u := f ∘ (Subtype.val : U → X))
    (v := L ∘ Subtype.val) (fun x => Y.back_rel _ x.property) (ct.tendsto.comp tv)
  change map (f ∘ (Subtype.val : U → X)) l ≤ 𝓝 (f o) at hw
  unfold l at hw
  rw [← map_map,map_comap_setCoe_val] at hw
  change map f (𝓝[U] o) ≤ 𝓝 (f o) at hw
  rw [nhdsWithin_eq_nhds.mpr m] at hw
  exact hw

def radial (p : S q × Ioo (0:ℝ) Y.width) := Y.back Y.z ((1+p.2.val) • p.1.val)

lemma radial_size (w : S q) (s : Ioo (0:ℝ) Y.width) :
    ‖(1+s.val) • w.val‖ ∈ Ioo 1 Y.C.radius := by
  rw [norm_smul,Real.norm_of_nonneg (by linarith [s.property.1] : 0 ≤ 1+s.val),
    BandPinch.unitNorm,mul_one]
  exact ⟨by linarith [s.property.1],by linarith [s.property.2,Y.radius]⟩

lemma along (w : S q) (s : Ioo (0:ℝ) Y.width) :
    Z.U.upper (D.inc (Y.radial (w,s))) (Y.face.disk ((1+s.val) • w.val)) :=
  Y.back_rel Y.z (Y.radial_size w s)

lemma radial_cont : Continuous Y.radial := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact Y.pull continuousAt_const (g := fun x : S q × Ioo (0:ℝ) Y.width =>
    (1+x.2.val) • x.1.val) (by fun_prop) (Y.radial_size p.1 p.2)

lemma at_depth (w : S q) :
    Y.H (1,w) = Y.radial (w,⟨Y.depth,Y.inside⟩) := by
  obtain ⟨p,hp,e,pass⟩ := Y.finish w
  apply D.emb.injective
  apply (layerUnique Z.U.high).2 _ _ _ pass
  have eq : p = (Y.z,Y.clip ((1+Y.depth) • w.val)) :=
    Prod.ext hp (Subtype.ext (e.trans (Y.clip_eq (Y.radial_size w ⟨Y.depth,Y.inside⟩).2).symm))
  rw [eq]
  exact Y.along _ _

def track (w : S q) : Path (core B w) (Y.radial (w,⟨Y.depth,Y.inside⟩)) :=
  ⟨⟨fun t => Y.H (t,w),Y.H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    Y.start w,Y.at_depth w⟩

lemma tracks : Continuous (fun a : S q × unitInterval => Y.track a.1 a.2) :=
  Y.H.continuous.comp continuous_swap

end Shell


/-- Before choosing a width, work in any sufficiently small neighborhood
of the source pole. Only the axis must be clear of the closed cap. -/
structure Ribbon (Z : Spanning W F) (D : Model J W.b) (A B : Datum D.M q r)
    (u v : S q) (L : BandPinch.Orth q) (δ : Path (core A u) (core B v)) where
  Y : Shell Z D B
  align : L u.val = v.val
  old : Represents (W := W) D A Z.early
  path : Path (core A u) (Y.radial (v,⟨Y.depth,Y.inside⟩))
  based : (path.trans (Y.track v).symm).Homotopic δ
  K : S q × ℝ → D.M
  b : ℝ
  speed : 0 < b
  O : Set (S q)
  large : O ∈ 𝓝 u
  start : ∀ a ∈ O, K (a,-1) = core A a
  axis_eq : ∀ t : unitInterval, K (u,2*t.val-1) = path t
  ck : ∀ z ∈ O ×ˢ Icc (-1:ℝ) 1, ContinuousAt K z
  inj : InjOn K (O ×ˢ Icc (-1:ℝ) 1)
  ext : MapsTo K (O ×ˢ Icc (-1:ℝ) 1) (Graph.Ext Z D)
  meet : ∀ a ∈ O, ∀ t ∈ Icc (-1:ℝ) 1, ∀ x, K (a,t) = core A x → a = x
  tests : ∀ {n : ℕ} {s : Set (Euclidean n)} {o : s} (g : s → S q) (a : s → ℝ),
    ContinuousAt g o → ContinuousAt a o → (g o,a o) ∈ O ×ˢ Icc (-1:ℝ) 1 →
    ((Plot (fun x => (g x).val) o ∧ Plot a o) ↔
      charts D.M.presentation s (fun x => K (g x,a x)) o)
  high : ∀ᶠ z in 𝓝 (u,(1:ℝ)), ∃ w : S q, w.val = L z.1.val ∧
    ∃ s : Ioo (0:ℝ) Y.width, s.val = Y.depth+b*(1-z.2) ∧ K z = Y.radial (w,s)
  clear : ∀ t ∈ Ico (-1:ℝ) 1, ∀ x, ‖x‖ ≤ 1+Y.depth →
    ¬ Z.U.upper (D.inc (K (u,t))) (Y.face.disk x)

namespace Ribbon
variable {Z : Spanning W F} {A B : Datum D.M q r} {δ : Path (core A u) (core B v)}
  (G : Ribbon Z D A B u v L δ)

def oldSphere (Z : Spanning W F) (a : S q) := axis Z.late ((sphereChange q).hom.map a)

lemma oldEmb (Z : Spanning W F) : Embedded J Z.U.c (ambient Subtype.val) (oldSphere Z) := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let j : S q → Wall (q+1) (r+1) := fun a => ((sphereChange q).hom.map a,Crossing.disk 0)
  have cj : Continuous j := (continuous_subtype_val.subtype_mk _).prodMk continuous_const
  have ij : Function.Injective j := fun _ _ h => Subtype.ext (congrArg (fun p => p.1.val) h)
  refine ⟨(Z.framed.1.continuous.comp cj).isClosedEmbedding
    (Z.framed.1.injective.comp ij) |>.isEmbedding,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact Z.framed.2.1 (mem_range_self _)
  intro z n s g o _
  refine Iff.trans ?_ (Z.framed.2.2 _ n s (j ∘ g) o rfl)
  constructor
  · intro h
    have p : Plot (fun x => (g x).val) o := h
    exact p.pair (f := fun _ => (Crossing.disk (0 : V (r+1))).val)
      ⟨univ,isOpen_univ,trivial,fun _ => (Crossing.disk (0 : V (r+1))).val,
        contDiffOn_const,EventuallyEq.rfl⟩
  intro h
  have p : Plot (fun x => ((g x).val,(Crossing.disk (0 : V (r+1))).val)) o := h
  exact p.comp isOpen_univ trivial contDiffOn_fst EventuallyEq.rfl

def k := Graph.late Z D ∘ G.K

include G in
lemma oldGraph (x : S q) : Z.U.upper (D.inc (core A x)) (oldSphere Z x) := by
  rw [G.old]
  exact Z.carried _

lemma cont_k {z} (m : z ∈ G.O ×ˢ Icc (-1:ℝ) 1) : ContinuousAt G.k z :=
  (Graph.cont Z D (G.ext m)).comp (G.ck _ m)

def strip (hh : 0 < h) (sub : N u h ⊆ G.O) : Strip J Z.U.c u h where
  pos := hh
  old := oldSphere Z
  marked := oldEmb Z
  k := G.k
  start := by
    intro a ha
    rw [k,Function.comp_apply,G.start _ (sub ha)]
    exact Graph.along Z D (G.oldGraph a)
  meet := by
    intro a ha t ht x e
    apply G.meet a (sub ha) t ht x
    apply D.emb.injective
    exact (layerUnique Z.U.high).2 _ _ _
      (Graph.rel Z D (G.ext (x := (a,t)) ⟨sub ha,ht⟩)) (by change Z.U.upper _ (G.k (a,t)); rw [e]; exact G.oldGraph x)
  inside := fun z hz =>
    (layerLevels Z.U.high _ _ (Graph.rel Z D (G.ext (x := z) ⟨sub hz.1,hz.2⟩))).2
  cont := fun z hz => (G.cont_k (z := z) ⟨sub hz.1,hz.2⟩).continuousWithinAt
  inj := (Graph.inj Z D).comp (G.inj.mono (prod_mono sub (Subset.refl _)))
    (G.ext.mono_left (prod_mono sub (Subset.refl _)))
  tests := by
    intro n s o g a cg ca ev
    apply (G.tests g a cg ca ⟨sub ev.self_of_nhds.1,ev.self_of_nhds.2⟩).trans
    apply Graph.tests Z D
    filter_upwards [ev] with x hx
    exact Graph.rel Z D (G.ext (x := (g x,a x)) ⟨sub hx.1,hx.2⟩)

lemma terminal :
    ∃ τ ∈ Ioo (0:ℝ) 1, ∀ᶠ a in 𝓝 u, ∀ t ∈ Ioc τ 1, ∃ w : S q, w.val = L a.val ∧
      ∃ s : Ioo (0:ℝ) G.Y.width, s.val = G.Y.depth+G.b*(1-t) ∧ G.K (a,t) = G.Y.radial (w,s) := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp G.high
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨τ,lo,hi⟩ := exists_between (max_lt zero_lt_one ha)
  refine ⟨τ,⟨lt_of_le_of_lt (le_max_left _ _) lo,hi⟩,?_⟩
  filter_upwards [hU] with x hx t ht
  exact h (a := (x,t)) ⟨hx,sub ⟨lt_trans (lt_of_le_of_lt (le_max_right _ _) lo) ht.1,
    ht.2.trans_lt hb⟩⟩

lemma clearance {τ : ℝ} (ht : τ < 1) :
    ∃ m ∈ Ioo (1+G.Y.depth) (1+G.Y.width), ∀ᶠ a in 𝓝 u,
      ∀ t ∈ Icc (-1:ℝ) τ, ∀ x, ‖x‖ ≤ m → G.Y.face.disk x ≠ G.k (a,t) := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let w := 1+G.Y.depth
  have wp : 0 < w := by unfold w; linarith [G.Y.pos]
  have wl : w < 1+G.Y.width := by unfold w; linarith [G.Y.inside.2]
  let P := fun (p : S q × ℝ) (z : ℝ × V (q+1)) =>
    G.Y.face.disk (p.2 • z.2) ≠ G.k (p.1,z.1)
  have ev : ∀ᶠ p in 𝓝 (u,w), ∀ z ∈ Icc (-1:ℝ) τ ×ˢ Metric.closedBall (0 : V (q+1)) 1,
      P p z := by
    apply (isCompact_Icc.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
    rintro ⟨t,x⟩ ⟨h,k⟩
    have le : ‖w • x‖ ≤ w := by
      rw [norm_smul,Real.norm_of_nonneg wp.le]
      exact mul_le_of_le_one_right wp.le (mem_closedBall_zero_iff.mp k)
    have mem : (u,t) ∈ G.O ×ˢ Icc (-1:ℝ) 1 :=
      ⟨mem_of_mem_nhds G.large,h.1,h.2.trans ht.le⟩
    have ne : G.Y.face.disk (w • x) ≠ G.k (u,t) := by
      intro eq
      apply G.clear t ⟨h.1,h.2.trans_lt ht⟩ _ le
      rw [eq]
      exact Graph.rel Z D (G.ext mem)
    have ct : ContinuousAt (fun p : (S q × ℝ) × (ℝ × V (q+1)) =>
        (G.Y.face.disk (p.1.2 • p.2.2),G.k (p.1.1,p.2.1))) ((u,w),(t,x)) :=
      by
        let X := (S q × ℝ) × (ℝ × V (q+1))
        have c₁ : Continuous (fun p : X => p.1.2 • p.2.2) := by unfold X; fun_prop
        have c₂ : Continuous (fun p : X => (p.1.1,p.2.1)) := by unfold X; fun_prop
        have d₁ := ContinuousAt.comp (x := ((u,w),(t,x))) (g := G.Y.face.disk)
          (f := fun p : X => p.1.2 • p.2.2) (G.Y.face.cont _ (le.trans_lt wl)) c₁.continuousAt
        have d₂ := ContinuousAt.comp (x := ((u,w),(t,x))) (g := G.k)
          (f := fun p : X => (p.1.1,p.2.1)) (G.cont_k mem) c₂.continuousAt
        exact d₁.prodMk d₂
    exact ct.eventually (isClosed_diagonal.isOpen_compl.eventually_mem (show (G.Y.face.disk (w • x),G.k (u,t)) ∈ (Set.diagonal R.W.X)ᶜ from ne))
  obtain ⟨U,hU,U₂,hV,ok⟩ := mem_nhds_prod_iff.mp ev
  obtain ⟨m,hm,bind⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT wl)).and (eventually_nhdsWithin_of_eventually_nhds
    (eventually_mem_set.mpr hV) : ∀ᶠ a in 𝓝[>] w, a ∈ U₂)).exists
  have pm := wp.trans hm.1
  refine ⟨m,hm,?_⟩
  filter_upwards [hU] with a ha t ht' x hx
  have small : m⁻¹ • x ∈ Metric.closedBall (0 : V (q+1)) 1 := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ m⁻¹)]
    exact (inv_mul_le_iff₀ pm).mpr (by rwa [mul_one])
  have ne : G.Y.face.disk (m • (m⁻¹ • x)) ≠ G.k (a,t) :=
    ok (a := (a,m)) ⟨ha,bind⟩ (t,m⁻¹ • x) ⟨ht',small⟩
  rwa [smul_inv_smul₀ pm.ne'] at ne

include G in
theorem join : Nonempty (Join Z D A B u v L δ) := by
  obtain ⟨τ,near,hi⟩ := G.terminal
  obtain ⟨m,room,ev⟩ := G.clearance near.2
  have fit : ∀ᶠ h : ℝ in 𝓝 0, (1+G.Y.depth)*Real.sqrt (1+h^2) < m := by
    have c : Continuous (fun h : ℝ => (1+G.Y.depth)*Real.sqrt (1+h^2)) := by fun_prop
    exact c.continuousAt.eventually (gt_mem_nhds (by simpa using room.1 :
      (1+G.Y.depth)*Real.sqrt (1+(0:ℝ)^2) < m))
  have safe := shrink_N u ((eventually_mem_set.mpr G.large).and (hi.and ev))
  obtain ⟨h,hh,lo,reach,fit'⟩ := (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0) |>
    eventually_mem_set.mpr |>.and (safe.and ((Stop.reachable G.Y.depth G.b near.2).and
      (fit.filter_mono nhdsWithin_le_nhds)))).exists
  have sub : N u h ⊆ G.O := fun _ ha => (lo _ ha).1
  refine ⟨{
    h := h
    η := G.Y.width
    d₀ := G.Y.depth
    depth := G.Y.inside
    align := G.align
    Y := G.Y.face
    C := G.strip hh sub
    initial := fun a => rfl
    apart := fun x _ a e => (G.Y.apart (G.Y.z,G.Y.clip x)).1 ⟨_,e.symm⟩
    P := G.Y.radial
    cont := G.Y.radial_cont
    radial := G.Y.along
    path := G.path
    Q := G.Y.track
    paths := G.Y.tracks
    based := G.based
    τ := τ
    b := G.b
    near := near
    speed := G.speed
    K := G.K
    ck := fun z hz => (G.ck z ⟨sub hz.1,hz.2⟩).continuousWithinAt
    start := fun a ha => G.start a (sub ha)
    axis_eq := G.axis_eq
    graph := fun a ha t ht => Graph.rel Z D (G.ext (x := (a,t)) ⟨sub ha,ht⟩)
    high := fun a ha => (lo a ha).2.1
    reach := reach
    margin := m
    room := room
    fit := fit'.le
    clear := fun a ha => (lo a ha).2.2 }⟩

end Ribbon


open BandTubeSpec

/-- The core path has prescribed end charts. Their restrictions to the
q-disks are the original parametrization and the requested signed one. -/
structure Road (Z : Spanning W F) (D : Model J W.b) (A B : Datum D.M q r)
    (u v : S q) (L : BandPinch.Orth q) (δ : Path (core A u) (core B v)) where
  Y : Shell Z D B
  align : L u.val = v.val
  old : Represents (W := W) D A Z.early
  path : Path (core A u) (Y.radial (v,⟨Y.depth,Y.inside⟩))
  based : (path.trans (Y.track v).symm).Homotopic δ
  embedded : GEO12.Embedding Bands.segment D.M path
  ext : ∀ t, path t ∈ Graph.Ext Z D
  meet : ∀ t x, path t = core A x → x = u
  clear : ∀ t : unitInterval, t ≠ 1 → ∀ x, ‖x‖ ≤ 1+Y.depth →
    ¬ Z.U.upper (D.inc (path t)) (Y.face.disk x)
  E : DiskChart q u
  f : Coord q r → D.M
  g : Coord q r → D.M
  left : LayerArcTube.EndChart path f 0
  right : LayerArcTube.EndChart path g 1
  start : ∀ᶠ a in 𝓝 u, f (0,E.e.symm a,0) = core A a
  b : ℝ
  speed : 0 < b
  high : ∀ᶠ z in 𝓝 (u,(1:ℝ)), ∃ w : S q, w.val = L z.1.val ∧
    ∃ s : Ioo (0:ℝ) Y.width, s.val = Y.depth+b*(1-z.2) ∧
      g ((z.2+1)/2,E.e.symm z.1,0) = Y.radial (w,s)

namespace Road
variable {Z : Spanning W F} {A B : Datum D.M q r} {δ : Path (core A u) (core B v)}
  (G : Road Z D A B u v L δ)

def param (p : S q × ℝ) : Coord q r := ((p.2+1)/2,G.E.e.symm p.1,0)

lemma domain_mem : u ∈ G.E.e.target :=
  (congrArg (fun z => z ∈ G.E.e.target) G.E.base).mp (G.E.e.map_source G.E.zero)

lemma origin : G.E.e.symm u = 0 := by
  exact (congrArg G.E.e.symm G.E.base).symm.trans (G.E.e.left_inv G.E.zero)

lemma param_ct {p : S q × ℝ} (h : p.1 ∈ G.E.e.target) : ContinuousAt G.param p := by
  have ct : ContinuousAt (G.E.e.symm ∘ Prod.fst) p :=
    ContinuousAt.comp (x := p) (g := G.E.e.symm) (f := Prod.fst)
      (G.E.e.symm.continuousAt h) continuousAt_fst
  exact ((continuousAt_snd.add continuousAt_const).div_const 2).prodMk
    (ct.prodMk continuousAt_const)

lemma param_axis (t : unitInterval) : G.param (u,2*t.val-1) = (t.val,0,0) := by
  simp [param,G.origin]

lemma param_inj : InjOn G.param (G.E.e.target ×ˢ (univ : Set ℝ)) := by
  intro a ha b hb eq
  have t : (a.2+1)/2 = (b.2+1)/2 := congrArg Prod.fst eq
  exact Prod.ext (G.E.e.symm.injOn ha.1 hb.1 (congrArg (fun x => x.2.1) eq)) (by linarith)

lemma tests {w : Coord q r → D.M} {n : ℕ} {s : Set (Euclidean n)} {o : s}
    {g : s → S q} {a : s → ℝ} (cg : ContinuousAt g o) (ca : ContinuousAt a o)
    (hg : g o ∈ G.E.e.target) (hw : BandTubes.Regular D.M w (G.param (g o,a o))) :
    (Plot (fun x => (g x).val) o ∧ Plot a o) ↔
      charts D.M.presentation s (fun x => w (G.param (g x,a x))) o := by
  let p := fun x => G.param (g x,a x)
  have cp : ContinuousAt p o := (G.param_ct hg).comp
    (f := fun x => (g x,a x)) (x := o) (cg.prodMk ca)
  have dic := disk_coord G.E hg cg
  obtain ⟨sm,rank⟩ := BandTubes.chartRank hw
  constructor
  · rintro ⟨ha,ht⟩
    have pt : Plot p o := (ht.comp isOpen_univ trivial
      (H := fun t => (t+1)/2) (by fun_prop) EventuallyEq.rfl).pair
      ((dic.mp ha).pair (f := fun _ => (0 : V r))
        ⟨univ,isOpen_univ,trivial,fun _ => 0,contDiffOn_const,EventuallyEq.rfl⟩)
    apply Atlas.chartPlot (M := D.M) (hw.1.self_of_nhds.continuousAt.comp
      (f := p) (x := o) cp)
    exact Rounding.plot_comp_near pt sm EventuallyEq.rfl
  intro h
  obtain ⟨v,dv,inv,_⟩ := Rounding.inverse_euclidean sm rank.bijective
  have pp : Plot p o := Rounding.plot_comp_near (Atlas.plotChart (M := D.M) h) dv
    (cp.eventually inv)
  refine ⟨dic.mpr (pp.comp isOpen_univ trivial (H := fun z => z.2.1)
    (by fun_prop) EventuallyEq.rfl),?_⟩
  apply pp.comp isOpen_univ trivial (H := fun z => 2*z.1-1) (by fun_prop)
  exact Eventually.of_forall fun x => by simp [p,param]; ring

include G in
theorem ribbon (hd : 5 ≤ d) (hq : 2 ≤ q) (hr : 2 ≤ r) (dim : q+(r+1) = d) :
    Nonempty (Ribbon Z D A B u v L δ) := by
  obtain ⟨ρ,w,N',pos,axis,left,right,smooth,rank,op⟩ :=
    LayerArcTube.tube (M := D.M) D.boundary (D.dim.trans dim.symm) hq hr
      (by rw [D.dim]; exact hd) BandArcs.standard G.path G.embedded G.f G.g G.left G.right
  let K := w ∘ G.param
  have ax (t : unitInterval) : K (u,2*t.val-1) = G.path t := by
    rw [show K (u,2*t.val-1) = w (G.param (u,2*t.val-1)) from rfl,G.param_axis]
    exact axis t
  have mem (t : unitInterval) : (t.val,(0:V q),(0:V r)) ∈ box q r ρ :=
    ⟨⟨by linarith [t.property.1],by linarith [t.property.2]⟩,
      Metric.mem_ball_self pos,Metric.mem_ball_self pos⟩
  have bij : InjOn w (box q r ρ) := fun x hx y hy e =>
    congrArg Subtype.val (op.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) e)
  have openBox : IsOpen (box q r ρ) := isOpen_Ioo.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have reg (z) (m : z ∈ box q r ρ) : BandTubes.Regular D.M w z :=
    ⟨(openBox.eventually_mem m).mono fun _ h => smooth.contMDiffAt (openBox.mem_nhds h),rank z m⟩
  have src : ∀ᶠ a in 𝓝 u, K (a,-1) = core A a := by
    have t : Tendsto (fun a : S q => ((0:ℝ),G.E.e.symm a,(0:V r))) (𝓝 u)
        (𝓝 (0 : Coord q r)) := by
      have c : ContinuousAt (fun a : S q => ((0:ℝ),G.E.e.symm a,(0:V r))) u :=
        continuousAt_const.prodMk ((G.E.e.symm.continuousAt G.domain_mem).prodMk continuousAt_const)
      change Tendsto _ _ (𝓝 ((0,0,0) : Coord q r))
      simpa [G.origin] using c.tendsto
    filter_upwards [t.eventually left,G.start] with a e h
    simpa [K,param] using e.trans h
  have dest : ∀ᶠ z in 𝓝 (u,(1:ℝ)), ∃ w : S q, w.val = L z.1.val ∧
      ∃ s : Ioo (0:ℝ) G.Y.width, s.val = G.Y.depth+G.b*(1-z.2) ∧ K z = G.Y.radial (w,s) := by
    have t : Tendsto G.param (𝓝 (u,(1:ℝ))) (𝓝 ((1,0,0) : Coord q r)) := by
      have e : G.param (u,1) = (1,0,0) := by norm_num [param,G.origin]
      rw [← e]
      exact (G.param_ct G.domain_mem).tendsto
    filter_upwards [t.eventually right,G.high] with z e he
    obtain ⟨x,hx,s,hs,eq⟩ := he
    refine ⟨x,hx,s,hs,e.trans ?_⟩
    simpa only [param,map_zero] using eq
  have basic : ∀ᶠ a in 𝓝 u, ∀ t ∈ Icc (-1:ℝ) 1, G.param (a,t) ∈ box q r ρ ∧
      K (a,t) ∈ Graph.Ext Z D := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    let s : unitInterval := ⟨(t+1)/2,by constructor <;> linarith [ht.1,ht.2]⟩
    have eq : 2*s.val-1 = t := by dsimp [s]; ring
    have m : G.param (u,t) ∈ box q r ρ := by rw [← eq,G.param_axis]; exact mem s
    have out : K (u,t) ∈ Graph.Ext Z D := by rw [← eq,ax]; exact G.ext s
    have c := G.param_ct (p := (u,t)) G.domain_mem
    exact (c.eventually (openBox.eventually_mem m)).and
      (((reg _ m).1.self_of_nhds.continuousAt.comp c).eventually
        ((Graph.isOpen Z D).eventually_mem out))
  obtain ⟨V,hV,opV,uv⟩ := mem_nhds_iff.mp
    ((G.E.e.open_target.eventually_mem G.domain_mem).and (src.and basic))
  have cl := (opV.isClosed_compl.isCompact.image (BandPinch.coreEmb A).continuous).isClosed
  have avoid : ∀ᶠ a in 𝓝 u, ∀ t ∈ Icc (-1:ℝ) 1, K (a,t) ∉ core A '' Vᶜ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    let s : unitInterval := ⟨(t+1)/2,by constructor <;> linarith [ht.1,ht.2]⟩
    have eq : 2*s.val-1 = t := by dsimp [s]; ring
    have m : G.param (u,t) ∈ box q r ρ := by rw [← eq,G.param_axis]; exact mem s
    have c : ContinuousAt K (u,t) := (reg _ m).1.self_of_nhds.continuousAt.comp
      (G.param_ct G.domain_mem)
    apply c.eventually (cl.isOpen_compl.eventually_mem ?_)
    rintro ⟨x,hx,e⟩
    rw [← eq,ax] at e
    exact hx ((G.meet s _ e.symm).symm ▸ uv)
  let O := V ∩ {a | ∀ t ∈ Icc (-1:ℝ) 1, K (a,t) ∉ core A '' Vᶜ}
  have inj : InjOn K (V ×ˢ Icc (-1:ℝ) 1) := by
    intro x hx y hy e
    apply G.param_inj ⟨(hV hx.1).1,trivial⟩ ⟨(hV hy.1).1,trivial⟩
    exact bij ((hV hx.1).2.2 _ hx.2).1 ((hV hy.1).2.2 _ hy.2).1 e
  refine ⟨{
    Y := G.Y
    align := G.align
    old := G.old
    path := G.path
    based := G.based
    K := K
    b := G.b
    speed := G.speed
    O := O
    large := inter_mem (opV.mem_nhds uv) avoid
    start := fun a ha => (hV ha.1).2.1
    axis_eq := ax
    ck := fun z hz => (reg _ ((hV hz.1.1).2.2 _ hz.2).1).1.self_of_nhds.continuousAt.comp
      (G.param_ct (hV hz.1.1).1)
    inj := inj.mono (prod_mono_left inter_subset_left)
    ext := fun _ hz => ((hV hz.1.1).2.2 _ hz.2).2
    meet := ?_
    tests := fun _ _ cg ca m => G.tests cg ca (hV m.1.1).1 (reg _ ((hV m.1.1).2.2 _ m.2).1)
    high := dest
    clear := ?_ }⟩
  · intro a ha t ht x e
    have xv : x ∈ V := by
      by_contra hx
      exact ha.2 _ ht ⟨x,hx,e.symm⟩
    have bottom : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
    exact congrArg Prod.fst (inj (x₁ := (a,t)) (x₂ := (x,-1)) ⟨ha.1,ht⟩ ⟨xv,bottom⟩
      (e.trans (hV xv).2.1.symm))
  intro t ht x hx
  let s : unitInterval := ⟨(t+1)/2,by constructor <;> linarith [ht.1,ht.2]⟩
  have eq : 2*s.val-1 = t := by dsimp [s]; ring
  rw [← eq,ax]
  exact G.clear s (by intro e; rw [e] at eq; norm_num at eq; linarith [ht.2]) _ hx

end Road


namespace CollarPath
open BandArcSpec SmoothManifolds.TransverseHomotopyData
open scoped Manifold
local instance : ChartedSpace Half unitInterval := chartsI

lemma intervalCoord (t : unitInterval) :
    ∃ f : (Fin 1 → ℝ) → ℝ, ContDiff ℝ ∞ f ∧
      ∀ s : unitInterval, f (extChartAt Bands.segment.model t s) = s.val := by
  have hc : chartAt Half t = intervalLeftChart ∨ chartAt Half t = intervalRightChart :=
    chart_mem_atlas Half t
  rcases hc with hc|hc
  · refine ⟨fun x => x 0,by fun_prop,fun s => ?_⟩
    change BandArcs.standard.model (chartAt Half t s) 0 = _
    rw [hc,BandArcs.standard.inclusion]
    rfl
  refine ⟨fun x => 1-x 0,by fun_prop,fun s => ?_⟩
  change 1-BandArcs.standard.model (chartAt Half t s) 0 = _
  rw [hc,BandArcs.standard.inclusion]
  exact sub_sub_cancel 1 s.val

lemma regular {M : GEO12.Manifold} {w : Coord q r → M} (t : unitInterval)
    (hw : BandTubes.Regular M w (t.val,0,0)) :
    BandArcs.RegularAt (M := M) BandArcs.standard (w ∘ BandTubes.line q r) t := by
  let : IsManifold Bands.segment.model ∞ unitInterval := BandArcs.standard.regular
  obtain ⟨f,hf,eq⟩ := intervalCoord t
  obtain ⟨l,hl,_,el⟩ := BandTubes.intervalAffine BandArcs.standard t
  let e := extChartAt Bands.segment.model t
  let P : (Fin 1 → ℝ) → Coord q r := fun x => (f x,0,0)
  have dP : ContDiff ℝ ∞ P := hf.prodMk contDiff_const
  have ca : ContMDiffAt Bands.segment.model 𝓘(ℝ,Coord q r) ∞ (BandTubes.line q r) t := by
    rw [show BandTubes.line q r = P ∘ e from funext fun x => Prod.ext (eq x).symm rfl]
    exact dP.contMDiff.contMDiffAt.comp t contMDiffAt_extChartAt
  have m : ContMDiffAt Bands.segment.model M.model ∞ (w ∘ BandTubes.line q r) t :=
    hw.1.self_of_nhds.comp t ca
  refine ⟨m,?_⟩
  rw [mfderiv_comp (f := BandTubes.line q r) t (hw.1.self_of_nhds.mdifferentiableAt (by simp))
    (ca.mdifferentiableAt (by simp))]
  apply hw.2.1.comp
  let T := l ∘ (@Prod.fst ℝ (V q × V r))
  have eq' : T ∘ BandTubes.line q r = e := funext fun s => (el s).symm
  have dT : ContMDiff 𝓘(ℝ,Coord q r) 𝓘(ℝ,Fin 1 → ℝ) ∞ T := (hl.comp contDiff_fst).contMDiff
  have eqv : T ∘ BandTubes.line q r =ᶠ[𝓝 t] extChartAt Bands.segment.model t :=
    Filter.EventuallyEq.of_eq eq'
  have der := eqv.mfderiv_eq (I := Bands.segment.model) (I' := 𝓘(ℝ,Fin 1 → ℝ))
  rw [mfderiv_comp (f := BandTubes.line q r) t ((dT _).mdifferentiableAt (by simp))
    (ca.mdifferentiableAt (by simp)),mfderiv_extChartAt_self] at der
  intro x y h
  have e' := congrArg (mfderiv 𝓘(ℝ,Coord q r) 𝓘(ℝ,Fin 1 → ℝ) T (BandTubes.line q r t)) h
  exact (DFunLike.congr_fun der x).symm.trans (e'.trans (DFunLike.congr_fun der y))

end CollarPath


namespace CollarPath
open BandArcSpec
local instance : ChartedSpace Half unitInterval := chartsI

lemma endProperties {M : GEO12.Manifold} {w : Coord q r → M} {x : unitInterval}
    {γ : unitInterval → M} (h : LayerArcTube.EndChart γ w x) :
    (∃ U ∈ 𝓝 x, InjOn γ U) ∧
      ∀ᶠ t in 𝓝 x, BandArcs.RegularAt (M := M) BandArcs.standard γ t := by
  let P := BandTubes.line q r
  have cp : Continuous P := by unfold P BandTubes.line; fun_prop
  have hr : BandTubes.Regular M w (P x) := ⟨h.1,h.2.1⟩
  have e : w ∘ P =ᶠ[𝓝 x] γ := h.2.2
  constructor
  · obtain ⟨V,hV,i⟩ := (BandTubes.nearRegular hr).1
    refine ⟨_,inter_mem e (cp.continuousAt.preimage_mem_nhds hV),?_⟩
    intro a ha b hb eq
    have he : P a = P b := i ha.2 hb.2
      (ha.1.trans (eq.trans hb.1.symm))
    exact Subtype.ext (congrArg Prod.fst he)
  filter_upwards [cp.continuousAt.eventually (BandTubes.regular_near hr),e.eventually_nhds]
    with t ht et
  have a := regular (M := M) t ht
  have e' : γ =ᶠ[𝓝 t] w ∘ P := Filter.EventuallyEq.symm et
  refine ⟨a.1.congr_of_eventuallyEq e',?_⟩
  rw [e'.mfderiv_eq]
  exact a.2

/-- Smooth an arc with end charts while keeping the open-interval image
in an open set that may exclude both endpoints. -/
theorem smooth (D : Model J W.b) (hd : 3 ≤ d) {a b : D.M} (ne : a ≠ b)
    (γ : Path a b) {f g : Coord q r → D.M}
    (left : LayerArcTube.EndChart γ f 0) (right : LayerArcTube.EndChart γ g 1)
    {V : Set D.M} (op : IsOpen V) (safe : ∀ x, x ≠ 0 → x ≠ 1 → γ x ∈ V) :
    ∃ η : Path a b, γ.Homotopic η ∧ LayerArcTube.EndChart η f 0 ∧
      LayerArcTube.EndChart η g 1 ∧ GEO12.Embedding Bands.segment D.M η ∧
      ∀ x, x ≠ 0 → x ≠ 1 → η x ∈ V := by
  let X := ({0,1} : Set unitInterval)
  have fin : X.Finite := (finite_singleton _).insert _
  have both (x) (hx : x ∈ X) : (∃ U ∈ 𝓝 x, InjOn γ U) ∧
      ∀ᶠ t in 𝓝 x, BandArcs.RegularAt (M := D.M) BandArcs.standard γ t := by
    rcases hx with rfl|hx
    · exact endProperties left
    rw [mem_singleton_iff.mp hx]
    exact endProperties right
  have ie : InjOn γ X := by
    intro x hx y hy e
    simp only [X,mem_insert_iff,mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rfl
    · exact (ne (γ.source.symm.trans (e.trans γ.target))).elim
    · exact (ne (γ.source.symm.trans (e.symm.trans γ.target))).elim
    · rfl
  obtain ⟨U,oU,sub,inj⟩ := ie.exists_isOpen_superset fin.isCompact
    (fun _ _ => γ.continuous.continuousAt) (fun x hx => (both x hx).1)
  let T := {x | BandArcs.RegularAt (M := D.M) BandArcs.standard γ x}
  have hT : X ⊆ interior T := fun x hx => mem_interior_iff_mem_nhds.mpr (both x hx).2
  obtain ⟨H,hH,cH,h⟩ := normal_exists_closure_subset fin.isClosed (oU.inter isOpen_interior)
    (subset_inter sub hT)
  let O : Set (Bands.segment × D.M) := Prod.fst ⁻¹' H ∪ Prod.snd ⁻¹' V
  have ho : IsOpen O := (hH.preimage continuous_fst).union (op.preimage continuous_snd)
  have inO (x) : (x,γ x) ∈ O := by
    by_cases hx : x ∈ X
    · exact .inl (cH hx)
    exact .inr (safe _ (fun e => hx (.inl e)) (fun e => hx (.inr e)))
  have sm : ContMDiffOn Bands.segment.model D.M.model ∞ (γ : Bands.segment → D.M)
      (interior T) := fun _ m => (interior_subset m).1.contMDiffWithinAt
  obtain ⟨η,hom,eq,ok,emb,_⟩ := Corridor.embedRegion (W := W) D hd γ ho inO isClosed_closure
    (cH.trans subset_closure) isOpen_interior (h.trans inter_subset_right) sm
    (fun _ m => (interior_subset (h m).2).2) (inj.mono (h.trans inter_subset_left))
    (Fin.elim0 : Fin 0 → PositionSpec.Stratum D.M) (fun i => Fin.elim0 i)
  have e (x) (hx : x ∈ X) : γ =ᶠ[𝓝 x] (η : unitInterval → D.M) :=
    eventuallyEq_of_mem (hH.mem_nhds (cH hx)) (eq.symm.mono subset_closure)
  refine ⟨η,hom,⟨left.1,left.2.1,?_⟩,⟨right.1,right.2.1,?_⟩,emb,?_⟩
  · filter_upwards [left.2.2,e 0 (.inl rfl)] with x hx ex using hx.trans ex
  · filter_upwards [right.2.2,e 1 (.inr rfl)] with x hx ex using hx.trans ex
  intro x x0 x1
  rcases ok x with m|m
  · rw [eq (subset_closure m)]
    exact safe x x0 x1
  exact m

end CollarPath

namespace Shell
variable {Z : Spanning W F} {A B : Datum D.M q r} (Y : Shell Z D B)

def safe (A : Datum D.M q r) : Set D.M :=
  {a | a ∈ Graph.Ext Z D ∧ a ∉ range (core A) ∧
    ∀ x, ‖x‖ ≤ 1+Y.depth → ¬ Z.U.upper (D.inc a) (Y.face.disk x)}

lemma safeOpen (A : Datum D.M q r) : IsOpen (Y.safe A) := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let K := Metric.closedBall (0 : V (q+1)) (1+Y.depth)
  have ck : IsClosed (Y.face.disk '' K) := by
    apply IsCompact.isClosed
    apply (isCompact_closedBall _ _).image_of_continuousOn
    intro x hx
    exact (Y.face.cont x ((mem_closedBall_zero_iff.mp hx).trans_lt
      (by linarith [Y.inside.2]))).continuousWithinAt
  have co := (isCompact_range (BandPinch.coreEmb A).continuous).isClosed
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨out,miss,clear⟩
  have m : Graph.late Z D a ∉ Y.face.disk '' K := by
    rintro ⟨x,hx,e⟩
    apply clear x (mem_closedBall_zero_iff.mp hx)
    rw [e]
    exact Graph.rel Z D out
  filter_upwards [(Graph.isOpen Z D).mem_nhds out,co.isOpen_compl.mem_nhds miss,
    (Graph.cont Z D out).preimage_mem_nhds (ck.isOpen_compl.mem_nhds m)] with b hb ob mb
  exact ⟨hb,ob,fun x hx rel => mb ⟨x,mem_closedBall_zero_iff.mpr hx,(Graph.along Z D rel).symm⟩⟩

lemma fromOld (ha : Represents (W := W) D A Z.early) (u : S q) :
    core A u ∈ Graph.Ext Z D ∧ ∀ x, ¬ Z.U.upper (D.inc (core A u)) (Y.face.disk x) := by
  have along : Z.U.upper (D.inc (core A u)) (Ribbon.oldSphere Z u) := by
    rw [ha]; exact Z.carried _
  exact ⟨⟨_,along⟩,fun x h => (Y.apart (Y.z,Y.clip x)).1
    ⟨_,(layerUnique Z.U.high).1 _ _ _ along h⟩⟩

lemma fromEnd (ha : Represents (W := W) D A Z.early) (v : S q) (s : Ioo (0:ℝ) Y.width) :
    Y.radial (v,s) ∈ Graph.Ext Z D ∧ Y.radial (v,s) ∉ range (core A) := by
  refine ⟨⟨_,Y.along v s⟩,?_⟩
  rintro ⟨a,h⟩
  exact (Y.fromOld ha a).2 _ (by rw [h]; exact Y.along v s)

lemma outer (ha : Represents (W := W) D A Z.early) (v : S q) (s : Ioo (0:ℝ) Y.width)
    (hs : Y.depth < s.val) : Y.radial (v,s) ∈ Y.safe A := by
  obtain ⟨a,b⟩ := Y.fromEnd ha v s
  refine ⟨a,b,?_⟩
  intro x hx h
  have e := (layerUnique Z.U.high).1 _ _ _ h (Y.along v s)
  have eq := Y.face.inj (hx.trans_lt (by linarith [Y.inside.2] : 1+Y.depth < 1+Y.width))
    ((Y.radial_size v s).2.trans_eq Y.radius.symm) e
  rw [eq,norm_smul,Real.norm_of_nonneg (by linarith [s.property.1] : 0 ≤ 1+s.val),
    BandPinch.unitNorm,mul_one] at hx
  linarith

end Shell

/-- To construct the joining arc it suffices to give a continuous path
with the end germs. The entire open interval avoids the core and cap. -/
theorem makeRoad {Z : Spanning W F} {A B : Datum D.M q r}
    {δ : Path (core A u) (core B v)} (hd : 5 ≤ d)
    (Y : Shell Z D B) (ha : Represents (W := W) D A Z.early) (lu : L u.val = v.val)
    (γ : Path (core A u) (Y.radial (v,⟨Y.depth,Y.inside⟩)))
    (based : (γ.trans (Y.track v).symm).Homotopic δ)
    (safe : ∀ x, x ≠ 0 → x ≠ 1 → γ x ∈ Y.safe A)
    (E : DiskChart q u) (f g : Coord q r → D.M)
    (left : LayerArcTube.EndChart γ f 0) (right : LayerArcTube.EndChart γ g 1)
    (start : ∀ᶠ a in 𝓝 u, f (0,E.e.symm a,0) = core A a) (b : ℝ) (speed : 0 < b)
    (high : ∀ᶠ z in 𝓝 (u,(1:ℝ)), ∃ w : S q, w.val = L z.1.val ∧
      ∃ s : Ioo (0:ℝ) Y.width, s.val = Y.depth+b*(1-z.2) ∧
        g ((z.2+1)/2,E.e.symm z.1,0) = Y.radial (w,s)) :
    Nonempty (Road Z D A B u v L δ) := by
  have endpt := Y.fromEnd ha v ⟨Y.depth,Y.inside⟩
  obtain ⟨α,h,lo,hi,emb,ok⟩ := CollarPath.smooth (W := W) D (by omega)
    (fun e => endpt.2 ⟨u,e⟩) γ left right (Y.safeOpen A) safe
  refine ⟨⟨Y,lu,ha,α,(h.symm.hcomp (.refl _)).trans based,emb,?_,?_,?_,E,f,g,lo,hi,
    start,b,speed,high⟩⟩
  · intro t
    by_cases a : t = 0
    · rw [a,α.source]; exact (Y.fromOld ha u).1
    by_cases z : t = 1
    · rw [z,α.target]; exact endpt.1
    exact (ok t a z).1
  · intro t x e
    by_cases a : t = 0
    · rw [a,α.source] at e
      exact (BandPinch.coreEmb A).injective e.symm
    by_cases z : t = 1
    · rw [z,α.target] at e
      exact (endpt.2 ⟨x,e.symm⟩).elim
    exact ((ok t a z).2.1 ⟨x,e.symm⟩).elim
  intro t z x hx
  by_cases a : t = 0
  · rw [a,α.source]; exact (Y.fromOld ha u).2 x
  exact (ok t a z).2.2 x hx

def Roads (W : Window J q (r+1)) (F : Sheet R (r+2) q) (D : Model J W.b) :=
  ∀ (Z : Spanning W F) (T : Sheet R (q+1) (r+1)), T ∈ Z.U.nextFeet →
  ∀ (A B : Datum D.M q r), Represents (W := W) D A Z.early →
    range (D.inc ∘ A.a) ⊆ range Z.early →
    Represents (W := W) D B T → range (D.inc ∘ B.a) ⊆ range T →
    ∀ (u v : S q) (L : BandPinch.Orth q), L u.val = v.val →
    ∀ δ : Path (core A u) (core B v), Nonempty (Road Z D A B u v L δ)

theorem spanOfRoads
    (roads : ∀ {d q r : ℕ} {R : Region.{0} d} {J : Height R}
      (W : Window J q (r+1)) (F : Sheet R (r+2) q) (D : Model J W.b),
      5 ≤ d → 2 ≤ q → 2 ≤ r → q+(r+1) = d → Roads W F D) : spanType := by
  apply spanOfJoins
  intro d q r R J W F D hd hq hr dim Z T ht A B ha sa hb sb u v L lu δ
  obtain ⟨G⟩ := roads W F D hd hq hr dim Z T ht A B ha sa hb sb u v L lu δ
  obtain ⟨C⟩ := G.ribbon hd hq hr dim
  exact C.join


namespace Shell
variable {Z : Spanning W F} {A B : Datum D.M q r} (Y : Shell Z D B)

/-- Move radially back from the provisional copy to the smaller depth. -/
def amount (d : ℝ) (t : unitInterval) := d+(Y.depth-d)*(1-t.val)

lemma amount_inside (hd : d₀ ∈ Ioo (0:ℝ) Y.depth) (t : unitInterval) :
    Y.amount d₀ t ∈ Ioo (0:ℝ) Y.width := by
  have m : 0 ≤ 1-t.val := sub_nonneg.mpr t.property.2
  have p := sub_pos.mpr hd.2
  unfold amount
  exact ⟨add_pos_of_pos_of_nonneg hd.1 (mul_nonneg p.le m),
    by linarith [mul_le_of_le_one_right p.le (by linarith [t.property.1] : 1-t.val ≤ 1),Y.inside.2]⟩

lemma shallower (hd : d₀ ∈ Ioo (0:ℝ) Y.depth) : d₀ ∈ Ioo (0:ℝ) Y.width :=
  ⟨hd.1,hd.2.trans Y.inside.2⟩

def retreat (hd : d₀ ∈ Ioo (0:ℝ) Y.depth) (w : S q) :
    Path (Y.radial (w,⟨Y.depth,Y.inside⟩)) (Y.radial (w,⟨d₀,Y.shallower hd⟩)) :=
  ⟨⟨fun t => Y.radial (w,⟨Y.amount d₀ t,Y.amount_inside hd t⟩),
    Y.radial_cont.comp (continuous_const.prodMk (Continuous.subtype_mk
      (by unfold amount; fun_prop) _))⟩,
    congrArg Y.radial (Prod.ext rfl (Subtype.ext (by change Y.amount d₀ 0 = Y.depth; simp [amount]))),
    congrArg Y.radial (Prod.ext rfl (Subtype.ext (by change Y.amount d₀ 1 = d₀; simp [amount])))⟩

lemma retreat_cont (hd : d₀ ∈ Ioo (0:ℝ) Y.depth) :
    Continuous (fun p : S q × unitInterval => Y.retreat hd p.1 p.2) := by
  let v : S q × unitInterval → Ioo (0:ℝ) Y.width :=
    fun p => ⟨Y.amount d₀ p.2,Y.amount_inside hd p.2⟩
  have c : Continuous v := by unfold v amount; fun_prop
  exact Y.radial_cont.comp (continuous_fst.prodMk c)

lemma trans_family {X ι : Type} [TopologicalSpace X] [TopologicalSpace ι]
    {a b c : ι → X} (p : ∀ w, Path (a w) (b w)) (q : ∀ w, Path (b w) (c w))
    (hp : Continuous (fun z : ι × unitInterval => p z.1 z.2))
    (hq : Continuous (fun z : ι × unitInterval => q z.1 z.2)) :
    Continuous (fun z : unitInterval × ι => ((p z.2).trans (q z.2)) z.1) := by
  have h : Continuous (fun z : ι × unitInterval => ((p z.1).trans (q z.1)) z.2) :=
    Path.trans_continuous_family p hp q hq
  exact Continuous.comp h (continuous_swap : Continuous (Prod.swap : unitInterval × ι → _))

lemma combined (hd : d₀ ∈ Ioo (0:ℝ) Y.depth) :
    Continuous (fun p : unitInterval × S q => ((Y.track p.2).trans (Y.retreat hd p.2)) p.1) := by
  exact trans_family (ι := S q) (X := D.M)
    (a := core B) (b := fun w => Y.radial (w,⟨Y.depth,Y.inside⟩))
    (c := fun w => Y.radial (w,⟨d₀,Y.shallower hd⟩))
    Y.track (Y.retreat hd) Y.tracks (Y.retreat_cont hd)

def reduce (hd : d₀ ∈ Ioo (0:ℝ) Y.depth) : Shell Z D B where
  G := Y.G
  member := Y.member
  C := Y.C
  z := Y.z
  apart := Y.apart
  depth := d₀
  pos := hd.1
  fit := by linarith [Y.fit,hd.2]
  H := ⟨_,Y.combined hd⟩
  start w := ((Y.track w).trans (Y.retreat hd w)).source
  finish w := by
    let s : Ioo (0:ℝ) Y.width := ⟨d₀,Y.shallower hd⟩
    refine ⟨(Y.z,Y.clip ((1+d₀) • w.val)),rfl,Y.clip_eq (Y.radial_size w s).2,?_⟩
    change Z.U.upper (D.inc (((Y.track w).trans (Y.retreat hd w)) 1)) _
    rw [((Y.track w).trans (Y.retreat hd w)).target]
    exact Y.along w s

lemma retreat_safe (hd : d₀ ∈ Ioo (0:ℝ) Y.depth) (ha : Represents (W := W) D A Z.early)
    (w : S q) {t : unitInterval} (ht : t ≠ 1) :
    Y.retreat hd w t ∈ (Y.reduce hd).safe A := by
  have lt : t.val < 1 := lt_of_le_of_ne t.property.2 (fun e => ht (Subtype.ext e))
  apply (Y.reduce hd).outer ha w (s := ⟨Y.amount d₀ t,Y.amount_inside hd t⟩)
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hd.2) (sub_pos.mpr lt))

/-- Compactness is only used for the path image. Its image through the
batch misses the free face, so it misses a slightly larger disk as well. -/
lemma depthFor {a b : D.M} (γ : Path a b) (ext : ∀ t, γ t ∈ Graph.Ext Z D)
    (off : ∀ t, γ t ∉ range (core A)) :
    ∃ d₀ : ℝ, ∃ hd : d₀ ∈ Ioo (0:ℝ) Y.depth, ∀ t, γ t ∈ (Y.reduce hd).safe A := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let k := Graph.late Z D ∘ γ
  have ck : Continuous k := continuous_iff_continuousAt.mpr fun t =>
    (Graph.cont Z D (ext t)).comp γ.continuous.continuousAt
  have cl := (isCompact_range ck).isClosed
  have clear : ∀ᶠ s : ℝ in 𝓝 0, ∀ x ∈ Metric.closedBall (0 : V (q+1)) 1,
      Y.face.disk ((1+s) • x) ∉ range k := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro x hx
    have eq : (1+(0:ℝ)) • x = x := by simp
    have le := mem_closedBall_zero_iff.mp hx
    have m : Y.face.disk ((1+(0:ℝ)) • x) ∉ range k := by
      rw [eq]
      rintro ⟨t,et⟩
      apply Y.in_disk Y.z le
      exact ⟨_,by change Z.U.upper _ (Y.face.disk x); rw [← et]; exact Graph.rel Z D (ext t)⟩
    have c : Continuous (fun p : ℝ × V (q+1) => (1+p.1) • p.2) := by fun_prop
    have h : ‖(1+(0:ℝ)) • x‖ < 1+Y.width := by rw [eq]; linarith [Y.inside.2,Y.pos]
    exact ((Y.face.cont _ h).comp (x := (0,x))
      (f := fun p : ℝ × V (q+1) => (1+p.1) • p.2) c.continuousAt).eventually
        (cl.isOpen_compl.eventually_mem m)
  obtain ⟨s,hs,hs'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT Y.pos)).and
    (clear.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨s,hs,fun t => ⟨ext t,off t,?_⟩⟩
  intro x hx pass
  have p : 0 < 1+s := by linarith [hs.1]
  have small : (1+s)⁻¹ • x ∈ Metric.closedBall (0 : V (q+1)) 1 := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (1+s)⁻¹)]
    exact (inv_mul_le_iff₀ p).mpr (by rwa [mul_one])
  apply hs' _ small
  rw [smul_inv_smul₀ p.ne']
  exact ⟨t,Graph.along Z D pass⟩

end Shell

/-- A short normal ray inside the old early sheet passes beyond the
half-sized neighborhood that is cleared from the middle path. -/
structure Lead (Z : Spanning W F) (D : Model J W.b) (A : Datum D.M q r) (u : S q) where
  old : Represents (W := W) D A Z.early
  tip : D.M
  path : Path (core A u) tip
  wall : ∀ t, D.inc (path t) ∈ range Z.early
  off : ∀ t, t ≠ 0 → path t ∉ range (core A)
  far : ∃ p, D.inc tip = Z.early p ∧ 1/2 < ‖p.2.val‖
  E : DiskChart q u
  f : Coord q r → D.M
  reg : BandTubes.Regular D.M f 0
  start : ∀ᶠ a in 𝓝 u, f (0,E.e.symm a,0) = core A a
  along : ∀ t : unitInterval, f (t.val/2,0,0) = path t

namespace Lead

variable {Z : Spanning W F} {A B : Datum D.M q r}
  (P : Lead Z D A u) (Y : Shell Z D B)

lemma apart {x : D.M} (mem : D.inc x ∈ range Z.early) :
    x ∈ Graph.Ext Z D ∧ ∀ z, ¬ Z.U.upper (D.inc x) (Y.face.disk z) := by
  obtain ⟨p,h⟩ := mem
  have g : Z.U.upper (D.inc x) (Z.late p) := h ▸ Z.carried p
  exact ⟨⟨_,g⟩,fun z e => (Y.apart (Y.z,Y.clip z)).1 ⟨_,(layerUnique Z.U.high).1 _ _ _ g e⟩⟩

lemma safe (t) (ht : t ≠ 0) : P.path t ∈ Y.safe A :=
  ⟨(apart Y (P.wall t)).1,P.off t ht,fun x _ => (apart Y (P.wall t)).2 x⟩

lemma middle (target : Z.U.nextFeet.Nonempty) (dim : q+(r+1) = d) (hr : 1 ≤ r)
    (γ : Path P.tip (Y.radial (v,⟨Y.depth,Y.inside⟩))) :
    ∃ η : Path P.tip (Y.radial (v,⟨Y.depth,Y.inside⟩)), γ.Homotopic η ∧
      (∀ t, η t ∈ Graph.Ext Z D) ∧ ∀ t, η t ∉ range (core A) := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere (q+1)) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk (r+1)) := Surgery.Radial.ballCompact
  have marked : Marked J W.b Z.early := Z.thin.1 ▸ Z.marked
  obtain ⟨C,rep,sub,e⟩ := SheetData.halfDatum (W := W) D dim marked
  obtain ⟨p,ep,far⟩ := P.far
  have start : P.tip ∉ range C.a := by
    rintro ⟨x,hx⟩
    have eq := marked.1.injective (ep.symm.trans ((congrArg D.inc hx.symm).trans (e x)))
    have m : ‖x.2.val‖ ≤ 1 := x.2.property
    rw [eq,SheetData.readHalf (by dsimp; linarith),norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)] at far
    dsimp at far
    linarith
  let y := Y.radial (v,⟨Y.depth,Y.inside⟩)
  have endpt : D.inc y ∉ range Z.early := fun h =>
    (apart Y h).2 _ (Y.along v ⟨Y.depth,Y.inside⟩)
  have dy : y ∉ range C.a := by
    rintro ⟨x,ex⟩
    exact endpt (sub ⟨x,congrArg D.inc ex⟩)
  let K := ({P.tip,y} : Set D.M)
  have ck : IsClosed K := ((finite_singleton _).insert _).isClosed
  have off : Disjoint K (range C.a) := disjoint_left.mpr (by
    rintro _ (rfl|h) m
    · exact start m
    exact dy (mem_singleton_iff.mp h ▸ m))
  let L := insert (D.inc y) (range Z.early)
  have cl : IsClosed L := isClosed_singleton.union (isCompact_range Z.marked.1.continuous).isClosed
  have dis (T) (hT : T ∈ Z.U.nextFeet) : Disjoint (range T) L := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ h
    rcases h with h|⟨p,h⟩
    · exact ((Graph.ext_iff Z y).mp (Y.fromEnd P.old v ⟨Y.depth,Y.inside⟩).1 T hT) ⟨x,h⟩
    exact (footOutside Z.U.high T hT x).2 ⟨_,h ▸ Z.carried p⟩
  obtain ⟨ξ,hξ,_,miss⟩ := Corridor.inBatch Z target dim hr D γ L cl
    (.inr ⟨p,ep.symm⟩) (.inl rfl) dis
  let M := K ∪ (Graph.Ext Z D)ᶜ
  have cm : IsClosed M := ck.union (Graph.isOpen Z D).isClosed_compl
  have dm : Disjoint M (range C.a) := by
    apply disjoint_left.mpr
    rintro _ (a|a) ⟨x,rfl⟩
    · exact disjoint_left.mp off a (mem_range_self _)
    exact a (apart Y (x := C.a x) (sub (mem_range_self _))).1
  obtain ⟨η,hη,_,avoid,extra⟩ := Bands.avoidFoot C hr ξ M cm dm (.inl (.inl rfl)) (.inl (.inr rfl))
  refine ⟨η,hξ.trans hη,?_,?_⟩
  · intro t
    rcases extra t with e|e
    · rw [e]
      exact (Graph.ext_iff Z _).mpr fun T hT => miss T hT t
    exact not_not.mp (fun h => e (.inr h))
  rintro t ⟨x,hx⟩
  have he : core C x = core A x := D.emb.injective ((rep x).trans (P.old x).symm)
  exact avoid t ⟨_,he.trans hx⟩


lemma based {X : Type} [TopologicalSpace X] {a b c e j : X}
    (p : Path a b) (q : Path c e) (r : Path e j) (δ : Path a c) (η : Path b e)
    (h : η.Homotopic (p.symm.trans (δ.trans q))) :
    ((p.trans (η.trans r)).trans (q.trans r).symm).Homotopic δ := by
  have h' := BandArcs.corridorClass p q.symm δ η (by simpa using h)
  rw [Path.trans_symm]
  open Path.Homotopic in
    exact (((trans_assoc p η r).symm.hcomp (Path.Homotopic.refl _))).trans
      ((trans_assoc (p.trans η) r _).trans
        (((Path.Homotopic.refl _).hcomp
          ((trans_assoc r r.symm q.symm).symm.trans
            (((trans_symm r).hcomp (Path.Homotopic.refl _)).trans (refl_trans _)))).trans h'))

def splice {d₀ : ℝ} (hd : d₀ ∈ Ioo (0:ℝ) Y.depth)
    (η : Path P.tip (Y.radial (v,⟨Y.depth,Y.inside⟩))) :
    Path (core A u) (Y.radial (v,⟨d₀,Y.shallower hd⟩)) :=
  P.path.trans (η.trans (Y.retreat hd v))

lemma first {d₀ : ℝ} (hd : d₀ ∈ Ioo (0:ℝ) Y.depth)
    (η : Path P.tip (Y.radial (v,⟨Y.depth,Y.inside⟩)))
    (t : unitInterval) (ht : t.val ≤ 1/2) :
    ∃ a : unitInterval, a.val = 2*t.val ∧ P.splice Y hd η t = P.path a := by
  rw [splice,Path.trans_apply,dite_eq_left ht]
  exact ⟨_,rfl,rfl⟩

lemma last {d₀ : ℝ} (hd : d₀ ∈ Ioo (0:ℝ) Y.depth)
    (η : Path P.tip (Y.radial (v,⟨Y.depth,Y.inside⟩)))
    (t : unitInterval) (ht : 3/4 < t.val) :
    ∃ a : unitInterval, a.val = 4*t.val-3 ∧ P.splice Y hd η t = Y.retreat hd v a := by
  rw [splice,Path.trans_apply,dite_eq_right (by linarith : ¬ t.val ≤ 1/2),Path.trans_apply,
    dite_eq_right (by dsimp; linarith)]
  exact ⟨_,by dsimp; ring,rfl⟩

lemma splice_safe {d₀ : ℝ} (hd : d₀ ∈ Ioo (0:ℝ) Y.depth)
    (η : Path P.tip (Y.radial (v,⟨Y.depth,Y.inside⟩)))
    (safe : ∀ t, η t ∈ (Y.reduce hd).safe A)
    (t : unitInterval) (t0 : t ≠ 0) (t1 : t ≠ 1) :
    P.splice Y hd η t ∈ (Y.reduce hd).safe A := by
  by_cases h : t.val ≤ 1/2
  · obtain ⟨a,ha,eq⟩ := P.first Y hd η t h
    rw [eq]
    apply P.safe
    intro e
    rw [e] at ha
    change (0:ℝ) = 2*t.val at ha
    exact t0 (Subtype.ext (show t.val = 0 by linarith))
  by_cases l : 3/4 < t.val
  · obtain ⟨a,ha,eq⟩ := P.last Y hd η t l
    rw [eq]
    apply Y.retreat_safe hd P.old
    intro e
    rw [e] at ha
    change (1:ℝ) = 4*t.val-3 at ha
    exact t1 (Subtype.ext (show t.val = 1 by linarith))
  rw [splice,Path.trans_apply,dite_eq_right h,Path.trans_apply,dite_eq_left (by dsimp; linarith)]
  exact safe _

/-- The final end chart need only be regular at the center. Its formulas
on the axis and q-plane prescribe the approach to the parallel copy. -/
def Arrival (Y : Shell Z D B) (E : DiskChart q u) (L : BandPinch.Orth q) (v : S q) :=
  ∀ {d₀ : ℝ} (hd : d₀ ∈ Ioo (0:ℝ) Y.depth), ∃ g : Coord q r → D.M,
    BandTubes.Regular D.M g (1,0,0) ∧
    (∀ t : unitInterval, g ((t.val+3)/4,0,0) = Y.retreat hd v t) ∧
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ z in 𝓝 (u,(1:ℝ)), ∃ w : S q, w.val = L z.1.val ∧
      ∃ s : Ioo (0:ℝ) Y.width, s.val = d₀+b*(1-z.2) ∧
        g ((z.2+1)/2,E.e.symm z.1,0) = Y.radial (w,s)

theorem road (target : Z.U.nextFeet.Nonempty) (dim : q+(r+1) = d) (hr : 1 ≤ r)
    (ht : 5 ≤ d) (lu : L u.val = v.val) (arr : Arrival Y P.E L v)
    (δ : Path (core A u) (core B v)) : Nonempty (Road Z D A B u v L δ) := by
  obtain ⟨η,h,ext,off⟩ := P.middle Y (v := v) target dim hr
    (P.path.symm.trans (δ.trans (Y.track v)))
  obtain ⟨d₀,hd,clear⟩ := Y.depthFor η ext off
  obtain ⟨g,reg,axis,b,pos,tip⟩ := arr hd
  have back : (Y.reduce hd).track v = (Y.track v).trans (Y.retreat hd v) := by
    ext t
    rfl
  refine makeRoad ht (Y.reduce hd) P.old lu (P.splice Y hd η) ?_ (P.splice_safe Y hd η clear)
    P.E P.f g ?_ ?_ P.start b pos tip
  · rw [back]
    exact based _ _ _ _ _ h.symm
  · refine ⟨P.reg.1,P.reg.2,?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (gt_mem_nhds (by norm_num : (0:unitInterval).val < 1/2))] with t hx
    obtain ⟨a,ha,e⟩ := P.first Y hd η t (le_of_lt hx)
    have eq : a.val/2 = t.val := by linarith
    rw [e,← P.along,eq]
  · refine ⟨reg.1,reg.2,?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (lt_mem_nhds (by norm_num : 3/4 < (1:unitInterval).val))] with t hx
    obtain ⟨a,ha,e⟩ := P.last Y hd η t hx
    have eq : (a.val+3)/4 = t.val := by linarith
    rw [e,← axis,eq]

end Lead

namespace EndCoordinates
open scoped Manifold
open Surgery (model)

lemma regular {M : GEO12.Manifold} {i j : ℕ} (dim : q+(r+1) = M.dim)
    {x : Coord q r} (U : domain i j → M) (f : Coord q r → domain i j)
    (smooth : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (inc ∘ f) z)
    (reg : ∀ᶠ z in 𝓝 x, ContMDiffAt (model i j) M.model ∞ U (f z) ∧
      Function.Bijective (mfderiv (model i j) M.model U (f z)))
    (g : ambientSpace i j → Coord q r) (dg : ContDiffAt ℝ ∞ g (inc (f x)))
    (inv : ∀ᶠ z in 𝓝 x, g (inc (f z)) = z) :
    BandTubes.Regular M (U ∘ f) x := by
  have df : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,Coord q r) (model i j) ∞ f z := by
    filter_upwards [smooth] with z hz
    have e : normalizeFirst (f x).1 ∘ (inc ∘ f) = f := funext fun a => normalize_inc _ _
    have d := (smooth_normalize (f x).1 (inc_ne (f z))).comp z hz.contMDiffAt
    rwa [e] at d
  have h : Function.Injective (mfderiv 𝓘(ℝ,Coord q r) (model i j) f x) := by
    have hd : ContMDiffAt (model i j) 𝓘(ℝ,Coord q r) ∞ (g ∘ inc) (f x) :=
      dg.contMDiffAt.comp _ (smooth_inc i j _)
    have e : (g ∘ inc) ∘ f =ᶠ[𝓝 x] id := inv
    have de := e.mfderiv_eq (I := 𝓘(ℝ,Coord q r)) (I' := 𝓘(ℝ,Coord q r))
    rw [mfderiv_comp x (hd.mdifferentiableAt (by simp))
      (df.self_of_nhds.mdifferentiableAt (by simp)),mfderiv_id] at de
    intro a b hab
    have eq := congrArg (mfderiv (model i j) 𝓘(ℝ,Coord q r) (g ∘ inc) (f x)) hab
    exact (DFunLike.congr_fun de a).symm.trans (eq.trans (DFunLike.congr_fun de b))
  refine ⟨?_,?_⟩
  · filter_upwards [df,reg] with z hz hU using hU.1.comp z hz
  have hin : Function.Injective (mfderiv 𝓘(ℝ,Coord q r) M.model (U ∘ f) x) := by
    rw [mfderiv_comp x (reg.self_of_nhds.1.mdifferentiableAt (by simp))
      (df.self_of_nhds.mdifferentiableAt (by simp))]
    exact reg.self_of_nhds.2.1.comp h
  exact ⟨hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv 𝓘(ℝ,Coord q r) M.model (U ∘ f) x).toLinearMap)
    (by change Module.finrank ℝ (Coord q r) = Module.finrank ℝ (Euclidean M.dim)
        simp [Coord,V,Euclidean,Module.finrank_prod,← dim]; omega)).mp hin⟩

variable {Z : Spanning W F} {A B : Datum D.M q r}

lemma sheet (dim : q+(r+1) = d) (m : Marked J W.b Z.early) (z : domain q r)
    (h : ‖z.2‖ < 2) :
    let U := LayerPosition.lift D m ∘ SheetData.half
    ContMDiffAt (model q r) D.M.model ∞ U z ∧
      Function.Bijective (mfderiv (model q r) D.M.model U z) := by
  let U := LayerPosition.lift D m ∘ SheetData.half
  have eq : D.inc ∘ U = Z.early ∘ SheetData.half := funext fun _ => lift_eq m _
  have n : {a : domain q r | ‖a.2‖ < 2} ∈ 𝓝 z :=
    continuous_snd.norm.continuousAt.eventually (gt_mem_nhds h)
  apply SheetData.regular z (dim.trans D.dim.symm)
  · filter_upwards [n] with y hy
    exact (lift_emb D m).continuous.continuousAt.comp (SheetData.halfContinuous hy)
  · exact ⟨_,n,fun _ hx _ hy e => SheetData.halfInj hx hy ((lift_emb D m).injective e)⟩
  intro n s g x e cg
  refine Iff.trans ?_ (D.compare _ n s (U ∘ g) x rfl).symm
  change _ ↔ charts R.W.smooth s ((D.inc ∘ U) ∘ g) x
  rw [eq]
  exact (SheetData.halfTest s g x (by rw [e]; exact h) cg).trans
    (m.2.2 _ n s (SheetData.half ∘ g) x rfl)

def pull (Y : Shell Z D B) (z : domain r q) :=
  Y.back ((sphereChange r).hom.map z.1) z.2

lemma pull_reg (dim : q+(r+1) = d) (Y : Shell Z D B) (z : domain r q)
    (h : ‖z.2‖ ∈ Ioo 1 Y.C.radius) :
    ContMDiffAt (model r q) D.M.model ∞ (pull Y) z ∧
      Function.Bijective (mfderiv (model r q) D.M.model (pull Y) z) := by
  have n : {y : domain r q | ‖y.2‖ ∈ Ioo 1 Y.C.radius} ∈ 𝓝 z :=
    continuous_snd.norm.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h)
  apply SheetData.regular z (by rw [D.dim]; omega)
  · filter_upwards [n] with y hy
    exact Y.pull (a := fun x : domain r q => (sphereChange r).hom.map x.1)
      (g := Prod.snd) ((continuous_subtype_val.comp continuous_fst).subtype_mk _).continuousAt
      continuousAt_snd hy
  · refine ⟨_,n,?_⟩
    intro x hx y hy e
    have eq := congrArg D.inc e
    have ex := Y.back_rel ((sphereChange r).hom.map x.1) (x := x.2) hx
    have ey := Y.back_rel ((sphereChange r).hom.map y.1) (x := y.2) hy
    unfold pull at eq
    rw [eq] at ex
    obtain ⟨a,b⟩ := Y.slice_inj hx.2 hy.2 ((layerUnique Z.U.high).1 _ _ _ ex ey)
    have ea := congrArg (fun w : HandleData.Sphere (r+1) => w.val) a
    exact Prod.ext (Subtype.ext ea) b
  intro n s g o eq cg
  have ha : ‖(g o).2‖ ∈ Ioo 1 Y.C.radius := by rwa [eq]
  have hv := cg.snd.norm.eventually (isOpen_Ioo.eventually_mem ha)
  let angular := fun t => (sphereChange r).hom.map (g t).1
  have through := Graph.tests Z D (pull Y ∘ g) (fun t => Y.slice (angular t) (g t).2)
    (hv.mono fun t ht => Y.back_rel (angular t) ht)
  refine Iff.trans ?_ ((Y.tests angular (fun t => (g t).2) cg.snd ha.2).trans through.symm)
  exact ⟨fun p => ⟨p.comp isOpen_univ trivial contDiffOn_fst EventuallyEq.rfl,
    p.comp isOpen_univ trivial contDiffOn_snd EventuallyEq.rfl⟩,fun p => p.1.pair p.2⟩


lemma lead (dim : q+(r+1) = d) (ha : Represents (W := W) D A Z.early)
    (u : S q) : Nonempty (Lead Z D A u) := by
  let H : (ℝ × V r) ≃L[ℝ] V (r+1) := ContinuousLinearEquiv.ofFinrankEq
    (by simp [V,Module.finrank_prod]; omega)
  let z := H (1,0)
  have nz : z ≠ 0 := fun e => one_ne_zero (congrArg Prod.fst
    (H.injective (e.trans (map_zero H).symm)) : (1:ℝ) = 0)
  have pn := norm_pos_iff.mpr nz
  let c : ℝ := (3/2)/‖z‖
  have pos : 0 < c := by unfold c; positivity
  have eq : c * ‖z‖ = 3/2 := div_mul_cancel₀ _ pn.ne'
  let E := BandTubes.centered u
  let m : Marked J W.b Z.early := Z.thin.1 ▸ Z.marked
  let j : domain q r → D.M := LayerPosition.lift D m ∘ SheetData.half
  let f : Coord q r → domain q r := fun a => (E.e a.2.1,H (2*c*a.1,a.2.2))
  let a : unitInterval → domain q r := fun t => (u,H (c*t.val,0))
  have ca : Continuous a := by unfold a; fun_prop
  have zero : ∀ x, j (x,0) = core A x := by
    intro x
    apply D.emb.injective
    change D.inc (LayerPosition.lift D m _) = _
    rw [lift_eq,ha]
    simp [SheetData.half,axis]
  have size (t : unitInterval) : ‖(a t).2‖ = (3/2) * t.val := by
    have e : (a t).2 = (c*t.val) • z := by simp [a,z,← map_smul]
    rw [e,norm_smul,Real.norm_of_nonneg (mul_nonneg pos.le t.property.1),← eq]
    ring
  have small (t : unitInterval) : ‖(a t).2‖ < 2 := by rw [size]; linarith [t.property.2]
  have cont : Continuous (j ∘ a) := continuous_iff_continuousAt.mpr fun t =>
    (sheet (D := D) dim m (a t) (small t)).1.continuousAt.comp ca.continuousAt
  let path : Path (core A u) (j (a 1)) :=
    ⟨⟨j ∘ a,cont⟩,by
      change j (u,H (c*0,0)) = core A u
      rw [mul_zero,show H (0,0) = 0 from map_zero H]
      exact zero u,rfl⟩
  have val (t : unitInterval) : D.inc (path t) = Z.early (SheetData.half (a t)) := lift_eq m _
  have norm (t : unitInterval) : ‖(SheetData.half (a t)).2.val‖ = (3/4)*t.val := by
    rw [SheetData.readHalf (small t),norm_smul,Real.norm_eq_abs,abs_of_pos
      (by norm_num : 0 < (2:ℝ)⁻¹),size]
    ring
  refine ⟨⟨ha,_,path,fun t => ⟨_,(val t).symm⟩,?_,⟨_,val 1,?_⟩,E,j ∘ f,?_,?_,?_⟩⟩
  · rintro t ht ⟨x,hx⟩
    have hit := m.1.injective ((val t).symm.trans ((congrArg D.inc hx.symm).trans (ha x)))
    have e : (SheetData.half (a t)).2.val = 0 := by
      change SheetData.half (a t) = (_,Crossing.disk 0) at hit
      rw [hit]
      simp [Crossing.disk]
    have a' := norm t
    rw [e,norm_zero] at a'
    exact ht (Subtype.ext (show t.val = 0 by linarith))
  · rw [norm]; norm_num
  · obtain ⟨P,hP,eP⟩ := BandTubes.sphereProjection E
    let g : ambientSpace q r → Coord q r := fun w =>
      ((H.symm w.2).1/(2*c),P w.1,(H.symm w.2).2)
    have f0 : f 0 = (u,0) := by
      change (E.e 0,H (2*c*0,0)) = (u,0)
      rw [E.base,mul_zero]
      exact Prod.ext rfl (map_zero H)
    refine regular (dim.trans D.dim.symm) j f ?_ ?_ g ?_ ?_
    · have t : Tendsto (fun a : Coord q r => a.2.1) (𝓝 0) (𝓝 0) :=
        continuousAt_snd.fst.tendsto
      filter_upwards [t.eventually (E.e.open_source.eventually_mem E.zero)] with y hy
      exact ((BandTubes.diskSmooth E hy).comp y contDiffAt_snd.fst).prodMk
        (H.contDiff.contDiffAt.comp y ((contDiffAt_const.mul contDiffAt_fst).prodMk
          contDiffAt_snd.snd))
    · have cf : Continuous (fun x => (f x).2) := by
        change Continuous (fun x : Coord q r => H (2*c*x.1,x.2.2))
        fun_prop
      filter_upwards [cf.norm.continuousAt.eventually
        (gt_mem_nhds (show ‖(f 0).2‖ < 2 by rw [f0]; simp))] with y hy
      exact sheet dim m _ hy
    · rw [f0]
      let o : ambientSpace q r := (u.val,0)
      have dp : ContDiffAt ℝ ∞ (P ∘ Prod.fst) o :=
        hP.comp (f := Prod.fst) o contDiffAt_fst
      have di : ContDiffAt ℝ ∞ (H.symm ∘ Prod.snd) o :=
        H.symm.contDiff.contDiffAt.comp o contDiffAt_snd
      exact (di.fst.div_const (2*c)).prodMk (dp.prodMk di.snd)
    · have t : Tendsto (fun a : Coord q r => a.2.1) (𝓝 0) (𝓝 0) :=
        continuousAt_snd.fst.tendsto
      filter_upwards [t.eventually eP] with y hy
      change ((H.symm (H (2*c*y.1,y.2.2))).1/(2*c),P (E.e y.2.1).val,
        (H.symm (H (2*c*y.1,y.2.2))).2) = y
      rw [H.symm_apply_apply,hy]
      exact Prod.ext (mul_div_cancel_left₀ _ (by positivity : 2*c ≠ 0)) rfl
  · have e : u ∈ E.e.target := (congrArg (fun x => x ∈ E.e.target) E.base).mp
      (E.e.map_source E.zero)
    filter_upwards [E.e.open_target.eventually_mem e] with x hx
    change j (E.e (E.e.symm x),H (2*c*0,0)) = _
    rw [E.e.right_inv hx,mul_zero,show H (0,0) = 0 from map_zero H]
    exact zero x
  intro t
  change j (E.e 0,H (2*c*(t.val/2),0)) = j (u,H (c*t.val,0))
  rw [E.base,show 2*c*(t.val/2) = c*t.val by ring]

lemma arrival (dim : q+(r+1) = d) (Y : Shell Z D B) (E : DiskChart q u)
    (lu : L u.val = v.val) : Lead.Arrival Y E L v := by
  intro d₀ hd
  let z : S r := (sphereChange r).inv.map Y.z
  let I := BandTubes.centered z
  let J' := BandTubes.turned E L lu
  let b := Y.depth-d₀
  have bp : 0 < b := sub_pos.mpr hd.2
  let R : ℝ → ℝ := fun t => 1+(d₀+4*b*(1-t))
  have dr : ContDiff ℝ ∞ R := by unfold R; fun_prop
  have r1 : R 1 = 1+d₀ := by simp [R]
  let x : Coord q r := (1,0,0)
  let f : Coord q r → domain r q :=
    fun p => (I.e p.2.2,R p.1 • (J'.e p.2.1).val)
  have norm (p : Coord q r) (h : 0 < R p.1) : ‖(f p).2‖ = R p.1 := by
    change ‖R p.1 • (J'.e p.2.1).val‖ = _
    rw [norm_smul,Real.norm_of_nonneg h.le,BandPinch.unitNorm,mul_one]
  have one : R x.1 ∈ Ioo 1 Y.C.radius := by
    change R 1 ∈ _
    rw [r1]
    exact ⟨by linarith [hd.1],by linarith [hd.2,Y.fit]⟩
  have near : ∀ᶠ p : Coord q r in 𝓝 x, R p.1 ∈ Ioo 1 Y.C.radius :=
    (dr.continuous.comp continuous_fst).continuousAt.eventually (isOpen_Ioo.eventually_mem one)
  have q0 : Tendsto (fun a : Coord q r => a.2.1) (𝓝 x) (𝓝 0) :=
    continuousAt_snd.fst.tendsto
  have r0 : Tendsto (fun a : Coord q r => a.2.2) (𝓝 x) (𝓝 0) :=
    continuousAt_snd.snd.tendsto
  have sm : ∀ᶠ p in 𝓝 x, ContDiffAt ℝ ∞ (inc ∘ f) p := by
    filter_upwards [q0.eventually (J'.e.open_source.eventually_mem J'.zero),
      r0.eventually (I.e.open_source.eventually_mem I.zero)] with p hq hr
    exact ((BandTubes.diskSmooth I hr).comp p contDiffAt_snd.snd).prodMk
      ((dr.contDiffAt.comp p contDiffAt_fst).smul
        ((BandTubes.diskSmooth J' hq).comp p contDiffAt_snd.fst))
  have reg : BandTubes.Regular D.M (pull Y ∘ f) x := by
    obtain ⟨P,hP,eP⟩ := BandTubes.sphereProjection J'
    obtain ⟨Q,hQ,eQ⟩ := BandTubes.sphereProjection I
    let g : ambientSpace r q → Coord q r := fun a =>
      (1-((‖a.2‖-1)-d₀)/(4*b),P (normalize a.2),Q a.1)
    refine regular (dim.trans D.dim.symm) (pull Y) f sm ?_ g ?_ ?_
    · filter_upwards [near] with p hp
      apply pull_reg dim Y
      rwa [norm p (zero_lt_one.trans hp.1)]
    · let y := inc (f x)
      have n : y.2 ≠ 0 := by
        apply norm_pos_iff.mp
        change 0 < ‖(f x).2‖
        rw [norm x (zero_lt_one.trans one.1)]
        exact zero_lt_one.trans one.1
      have dn : ContDiffAt ℝ ∞ (fun a : ambientSpace r q => ‖a.2‖) y :=
        contDiffAt_snd.norm ℝ n
      have ds : ContDiffAt ℝ ∞ (fun a : ambientSpace r q => normalize a.2) y :=
        (dn.inv (norm_ne_zero_iff.mpr n)).smul contDiffAt_snd
      have py : normalize y.2 = v.val := by
        change normalize (R x.1 • (J'.e 0).val) = _
        rw [normalize_smul_of_pos (zero_lt_one.trans one.1),J'.base,BandPinch.fixedNorm]
      have qy : y.1 = z.val := congrArg Subtype.val I.base
      have p : ContDiffAt ℝ ∞ P (normalize y.2) := py.symm ▸ hP
      have q' : ContDiffAt ℝ ∞ Q y.1 := qy.symm ▸ hQ
      exact (contDiffAt_const.sub (((dn.sub contDiffAt_const).sub contDiffAt_const).div_const _)).prodMk
        ((p.comp y ds).prodMk (q'.comp y contDiffAt_fst))
    filter_upwards [q0.eventually eP,r0.eventually eQ,near] with a ha hz hs
    have pp := zero_lt_one.trans hs.1
    change (1-((‖(f a).2‖-1)-d₀)/(4*b),P (normalize (R a.1 • (J'.e a.2.1).val)),
      Q (I.e a.2.2).val) = a
    rw [norm a pp,normalize_smul_of_pos pp,BandPinch.fixedNorm,ha,hz]
    refine Prod.ext ?_ rfl
    change 1-((R a.1-1)-d₀)/(4*b) = a.1
    unfold R
    rw [add_sub_cancel_left,add_sub_cancel_left,mul_div_cancel_left₀ _ (by positivity : 4*b ≠ 0)]
    ring
  have on (t : ℝ) (p : V q) :
      (pull Y ∘ f) (t,p,0) = Y.back Y.z (R t • (J'.e p).val) := by
    change Y.back ((sphereChange r).hom.map (I.e 0)) _ = _
    rw [I.base]
    rfl
  refine ⟨_,reg,?_,2*b,by positivity,?_⟩
  · intro t
    rw [on,J'.base]
    have e : R ((t.val+3)/4) = 1+Y.amount d₀ t := by unfold R Shell.amount b; ring
    rw [e]
    rfl
  have mem : u ∈ E.e.target :=
    (congrArg (fun a => a ∈ E.e.target) E.base).mp (E.e.map_source E.zero)
  let s : S q × ℝ → ℝ := fun a => d₀+2*b*(1-a.2)
  have inside : s (u,1) ∈ Ioo (0:ℝ) Y.width := by simpa [s] using Y.shallower hd
  have cs : Continuous s := by unfold s; fun_prop
  filter_upwards [cs.continuousAt.eventually (isOpen_Ioo.eventually_mem inside),
    continuousAt_fst.eventually (E.e.open_target.eventually_mem mem)] with a hs he
  refine ⟨BandTubes.turn L a.1,rfl,⟨s a,hs⟩,rfl,?_⟩
  have eq : J'.e (E.e.symm a.1) = BandTubes.turn L a.1 :=
    congrArg (BandTubes.turn L) (E.e.right_inv he)
  have e : R ((a.2+1)/2) = 1+s a := by unfold R s; ring
  rw [on,eq,e]
  rfl

end EndCoordinates

theorem roads (hd : 5 ≤ d) (_hq : 2 ≤ q) (hr : 2 ≤ r) (dim : q+(r+1) = d) :
    Roads W F D := by
  intro Z T ht A B ha sa hb sb u v L lu δ
  let z : S r := ⟨EuclideanSpace.single 0 (1:ℝ),mem_sphere_zero_iff_norm.mpr (by simp)⟩
  obtain ⟨Y⟩ := Shell.exists_shell ht hb ((sphereChange r).hom.map z)
  obtain ⟨P⟩ := EndCoordinates.lead dim ha u
  exact P.road Y ⟨_,ht⟩ dim (by omega) hd lu (EndCoordinates.arrival dim Y P.E lu) δ

end Rollover

theorem span : spanType := Rollover.spanOfRoads fun _ _ _ hd hq hr dim =>
  Rollover.roads hd hq hr dim

end IndexGeometry.TOP08.LayerFramedBands
