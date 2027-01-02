import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DirectImage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.IndexNormal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DirectImageTubes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DirectImageProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DirectImageIndependence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DirectImageIsotopy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DirectImageStable
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_9
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Embedding

noncomputable section
open IndexGeometry.GEO12 Topology
namespace IndexGeometry.TOP05.DirectImage
open DirectImageSpec IndexNormalSpec ThomIsoSpec
open DirectImageIndependence (readsExists extensionExists musical)
set_option maxHeartbeats 1600000

theorem theory : Nonempty Theory := by
  obtain ⟨t,e,r,m,ht,hm,hg,hi,hn,hd,ha⟩ := ThomIso.complexThom.2
  exact ⟨⟨t,e,r,m,ht,hm,hg,hi,hn,hd,ha⟩⟩

variable {M : Manifold} {n : ℕ} {i : M → V n} {C : TM M → EndV n}

theorem hasMetric (hc : Closed M) : Nonempty (RiemannianMetric M) := by
  let := hc.1
  obtain ⟨n,i,hi,he,hd⟩ := GEO12.Support.existsEuclideanEmbedding M
  exact (IndexNormal.metrics i hc ⟨hi,hd,he.isEmbedding⟩).1

/-- Read the compactly supported input on the base pair, multiply by the
Koszul class relative to both boundary faces, and collapse the tube complement. -/
theorem computes (B : Theory) (g h : RiemannianMetric M)
    [LocallyCompactSpace (Cot M g)] [T2Space (Cot M g)]
    (T : Tube i C) (d : TM M ≃ₜ Cot M g)
    (hd : ∀ z, d z = (⟨z.1,h.g z.1 z.2⟩ : Cot M g)) :
    ∃ f, Computes B g h T f := by
  obtain ⟨b,hb⟩ := readsExists T.P (T.j ∘ d.symm)
    (T.opened.comp d.symm.isOpenEmbedding)
    (by rw [Set.range_comp, d.symm.surjective.range_eq, Set.image_univ,T.image])
  obtain ⟨a,ha⟩ := extensionExists (relative T.A) T.k T.tube
  obtain ⟨e,he⟩ := B.iso _ _ _ T.A 0
  refine ⟨a.comp (e.toAddMonoidHom.comp b.toAddMonoidHom),d,b,a,hd,hb,ha,?_⟩
  exact fun x => congrArg a (he (b x))

/-- The reference metric identifies the tangent bundle with the cotangent
bundle equipped with the topology transported by its musical isomorphism. -/
theorem reference (g : RiemannianMetric M) :
    ∃ d : TM M ≃ₜ Cot M g, ∀ z, d z = flat g z := by
  let e := musical g
  let f : TM M ≃ Cot M g := {
    toFun := flat g
    invFun := fun w => ⟨w.1,(e w.1).symm w.2⟩
    left_inv := by
      rintro ⟨x,v⟩
      change (⟨x,(e x).symm (e x v)⟩ : TM M) = _
      rw [LinearEquiv.symm_apply_apply]
    right_inv := by
      rintro ⟨x,v⟩
      change (⟨x,e x ((e x).symm v)⟩ : Σ y, Cotangent M y) = _
      rw [LinearEquiv.apply_symm_apply] }
  refine ⟨⟨f,continuous_coinduced_rng,?_⟩,fun _ => rfl⟩
  apply continuous_coinduced_dom.mpr
  change Continuous (f.symm ∘ f)
  rw [f.symm_comp_self]
  exact continuous_id

theorem cotSpace (hc : Closed M) (g : RiemannianMetric M) :
    LocallyCompactSpace (Cot M g) ∧ T2Space (Cot M g) := by
  let := hc.1
  obtain ⟨n,j,hj,he,hd⟩ := GEO12.Support.existsEuclideanEmbedding M
  obtain ⟨d,_⟩ := reference g
  have h := (IndexNormal.closedEmbedding hc (i := j) ⟨hj,hd,he.isEmbedding⟩).comp
    d.symm.isClosedEmbedding
  exact ⟨h.locallyCompactSpace,h.isEmbedding.t2Space⟩

/-- Fix one presentation for each embedding. -/
theorem initial (hc : Closed M) (g : RiemannianMetric M)
    [LocallyCompactSpace (Cot M g)] [T2Space (Cot M g)] (B : Theory) :
    ∃ F : Family M g, ∀ {n : ℕ} (i : M → V n) (hi : Embedded i),
      ∃ C, Splitting i C ∧ ∃ T : Tube i C, DiskBase T ∧ Computes B g g T (F i hi) := by
  obtain ⟨d,hd⟩ := reference g
  have aux (n : ℕ) (i : M → V n) (hi : Embedded i) :
      ∃ f, ∃ C, Splitting i C ∧ ∃ T : Tube i C, DiskBase T ∧ Computes B g g T f := by
    obtain ⟨C,hC⟩ := IndexNormal.splittingExists i hc hi
    obtain ⟨T,hT,_⟩ := DirectImageTubes.tubes i hc hi C hC ∅ isCompact_empty
      Set.univ isOpen_univ (Set.subset_univ _)
    obtain ⟨f,hf⟩ := computes B g g T d hd
    exact ⟨f,C,hC,T,hT,hf⟩
  choose F hF using aux
  exact ⟨fun {n} => F n,fun {n} => hF n⟩

/-- With the formula valid for every presentation, any individual computation
determines the same homomorphism, including its action on all virtual classes. -/
theorem computes_iff {g : RiemannianMetric M}
    [LocallyCompactSpace (Cot M g)] [T2Space (Cot M g)]
    {F : Family M g} (hF : Formula F) (hi : Embedded i) (hC : Splitting i C)
    (T : Tube i C) (h : RiemannianMetric M) (B : Theory)
    (f : Kc (Cot M g) →+ Kc (Ambient n)) :
    Computes B g h T f ↔ f = F i hi := by
  refine ⟨?_, fun e => e.symm ▸ hF i hi C hC T h B⟩
  rintro ⟨d,b,a,hd,hb,ha,hf⟩
  obtain ⟨d',b',a',hd',hb',ha',hf'⟩ := hF i hi C hC T h B
  have ed : d = d' := Homeomorph.ext fun z => (hd z).trans (hd' z).symm
  subst d'
  have eb := DirectImageIsotopy.reads_unique hb hb'
  have ea := DirectImageIsotopy.extension_eq ha ha'
    ⟨fun _ => T.k, rfl, rfl, T.tube.prodMap IsOpenEmbedding.id⟩
  subst b'
  subst a'
  exact AddMonoidHom.ext fun x => (hf x).trans (hf' x).symm

section
open CentralSpec.Periodic (Connective Inversion)
open JointGeometry.Spectra.Specs (BasedMap)
open KoszulClassSpec (ImageMap ClassesFor BetaPower desc PullImage glued)
open ProductOperator (idx idx_graph)

/-- In the action used by `BottProduct`, the right factor is the external
power of the positive Bott class. The comparison map is induced by a
complex linear isometry on the whole disk. Rank zero gives the unit. -/
theorem bottFactor (B : Theory) {r : ℕ} {g : (trivial r).Metric}
    (A : Data pt (trivial r) g) :
    let z := idx (spherePair A) (RelativeKSpec.mk A.model.rep)
    (∀ (P : ProductSpec.Pair.{0}) (x : KU P 0),
      act B.e B.r B.m P (spherePair A) (ProductSpec.prod P (spherePair A))
        (ContinuousMap.id _) (fun _ h => h) (RelativeKSpec.mk A.model.rep) 0 x =
        Products.boxK P (spherePair A) x z) ∧
    ∃ (K : Connective) (U : Inversion K) (I : ImageMap U)
      (E : PlaneBundle ℂ Unit) (k : E.Metric) (s : E.Fiber () ≃ₗ[ℂ] (trivial r).Fiber ())
      (_c : CompactSpace (Thom.Disk E k)) (_d : T2Space (Thom.Disk E k))
      (l : IsClosed (Thom.boundary E k)) (u : ClassesFor E k)
      (b : BundleKSpec.reduced ℂ (BundleKSpec.pairSpace _ l))
      (q : BasedMap (BundleKSpec.pairSpace _ l) (Products.space (spherePair A))),
      (∀ v w, (trivial r).inner g () (s v) (s w) = E.inner k () v w) ∧
      (∀ p : Thom.Disk E k, ∃ y : Thom.Disk (trivial r) g,
        y.val = (trivial r).point () (s (E.vector p.val)) ∧
        q (GluingSpec.collapse _ l p) = GluingSpec.collapse _ A.closed y) ∧
      BetaPower I B.m B.r r E k u ∧ desc ⟨_,_,l⟩ u b ∧ PullImage I q b z := by
  intro z
  constructor
  · intro P x
    exact (DirectImageStable.act_zero B P (spherePair A) (ProductSpec.prod P (spherePair A))
      (ContinuousMap.id _) (fun _ h => h) (RelativeKSpec.mk A.model.rep) x).trans
        (Products.res_id _ _)
  obtain ⟨K,U,_,_,I,_,_,_,_,_,_,_,_,_,_,_,fibers⟩ := KoszulClass.comparisonResult
  have hz : ∀ D : KoszulSpec.Model (trivial r) g, glued D A.closed z := by
    intro D
    have he : z = idx (spherePair A) (RelativeKSpec.mk D.rep) :=
      congrArg (idx (spherePair A)) (KoszulClass.uniqueTriple A.model D)
    rw [he]
    exact idx_graph (spherePair A) D.rep
  exact ⟨K,U,I,fibers B.m B.r B.laws (trivial r) g A.closed z hz ()⟩

end

/-- The direct image of TOP-05, 5.4. Choose a disk presentation for each
embedding, then compare with every other choice before applying the isotopy
and stabilization theorems to this one family. -/
theorem directImage : DirectImageSpec.result := by
  refine ⟨theory, DirectImageTubes.tubes, DirectImageProducts.products, ?_⟩
  intro M hc
  refine ⟨hasMetric hc, ?_⟩
  intro g
  obtain ⟨hl,hh⟩ := cotSpace hc g
  obtain ⟨B⟩ := theory
  obtain ⟨F,hF⟩ := initial hc g B
  have formula : Formula F := by
    intro n i hi D hD U h B'
    obtain ⟨C,hC,T,hT,hf⟩ := hF i hi
    exact DirectImageIndependence.changeData g hc i hi C D hC hD T U hT B B' h _ hf
  exact ⟨hl, hh, F, formula, DirectImageIsotopy.result M hc g F formula,
    DirectImageStable.result M hc g F formula⟩

end IndexGeometry.TOP05.DirectImage
