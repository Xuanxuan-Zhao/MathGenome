import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ComplexProjectiveRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CutExteriorCap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CutExteriorClass
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SmoothPD

noncomputable section
namespace IndexGeometry.TOP08.CutExteriorCap
open DualCells FlagCap FlagComparison SmoothBoundaryOrientation
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.Topology
open P202Specs.LocalOrientation P202.LocalOrientation
open Set
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2500000

section
variable {X : Type} [TopologicalSpace X] [T1Space X] {n : ℕ}

def localInclusion (V : Set X) (x : V) :
    subPair ({x}ᶜ : Set V) ⟶ subPair ({x.val}ᶜ : Set X) :=
  ⟨TopCat.ofHom (inc V), fun _ h e => h (Subtype.ext e)⟩

lemma localIso (V : Set X) (x : V) (hx : x.val ∈ interior V) (n : ℕ) :
    IsIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (localInclusion V x)) := by
  have hs : closure Vᶜ ⊆ interior ({x.val}ᶜ : Set X) := by
    rw [closure_compl,isClosed_singleton.isOpen_compl.interior_eq]
    exact compl_subset_compl.mpr (singleton_subset_iff.mpr hx)
  let D : P202Specs.Excision.Data := ⟨subPair {x.val}ᶜ,Vᶜ,
    subset_closure.trans (hs.trans interior_subset),hs⟩
  let e : subPair ({x}ᶜ : Set V) ≅ D.excised :=
    { hom := ⟨TopCat.ofHom ⟨fun y => ⟨y.val,fun h => h y.property⟩,
        continuous_subtype_val.subtype_mk _⟩, fun _ h a => h (Subtype.ext a)⟩
      inv := ⟨TopCat.ofHom ⟨fun y => ⟨y.val,not_not.mp y.property⟩,
        continuous_subtype_val.subtype_mk _⟩, fun _ h a => h (congrArg Subtype.val a)⟩
      hom_inv_id := PairMap.ext _ _ rfl
      inv_hom_id := PairMap.ext _ _ rfl }
  haveI := excision_integer ℤ D n
  rw [show localInclusion V x = e.hom ≫ D.inclusion from PairMap.ext _ _ rfl,
    Functor.map_comp]
  exact ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).mapIso e ≪≫
    asIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map D.inclusion)).isIso_hom

lemma restrictGenerator (V : Set X) (x : V) (hx : x.val ∈ interior V)
    (z : ZChain V n) (hc : relCycle {x}ᶜ z)
    (hp : relCycle {x.val}ᶜ (pushL (inc V) n z))
    (hg : IsGenerator ℤ (cls {x.val}ᶜ _ hp)) :
    IsGenerator ℤ (cls {x}ᶜ z hc) := by
  let f := (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (localInclusion V x)
  haveI : IsIso f := localIso V x hx n
  have he : f (cls {x}ᶜ z hc) = cls {x.val}ᶜ _ hp :=
    SmoothPD.Skeletal.cls_map (localInclusion V x) z hc hp
  rw [← he,generator_zsmul] at hg
  rw [generator_zsmul]
  have hf := (ModuleCat.mono_iff_injective f).mp inferInstance
  constructor
  · intro a b hab
    apply hg.injective
    dsimp
    exact (map_zsmul f.hom a _).symm.trans ((congrArg f.hom hab).trans (map_zsmul f.hom b _))
  · intro y
    obtain ⟨m,hm⟩ := hg.surjective (f y)
    exact ⟨m,hf ((map_zsmul f.hom m _).trans hm)⟩
end

open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec TubeSpec.Conclusion
open P202.Cellular KTheoryFoundations.RelativeObstructionStages

attribute [local instance] subcomplexCWStructure
/-- At an interior point of the exterior, the entire excised tube union and the old boundary avoid the point. Thus the comparison in Restricts descends to local homology. -/
lemma restrictedFundamental {X : TopCat.{0}} {ξ : Oriented X} {k m : ℕ}
    (P : Representative (2*k+1) ξ) [CWStructure P.M]
    (a : Fin m → Tube P.M (k+1) (k+1))
    (hi : Function.Injective (fun u : Fin m × Face (k+1) (k+1) => attach (a u.1) u.2))
    (U S V : Subcomplex P.M) (hu : U.carrier = unionTubes a)
    (hs : S.carrier = seam a) (hv : V.carrier = exterior a)
    (L : @Subcomplex V _ (subcomplexCWStructure V))
    (hl : L.carrier = (inclusion V) ⁻¹' (S.carrier ∪ NormalMapSpec.bd P.M))
    (x : PDSpec.cycles (X := TopCat.of V) L.carrier (2*k+1))
    (hr : CutExteriorClassSpec.Restricts P U V L x)
    (hf : ∀ c : TubeTarget.Cy (NormalMapSpec.bd P.M) (2*k+1), PDSpec.cls c = P.z →
      fundamental (NormalMapSpec.bd P.M) c.val) :
    fundamental L.carrier x.val := by
  obtain ⟨c,cU,xU,hc,ec,ex,he⟩ := hr
  have dim := P.dim
  obtain ⟨closed,_,_,se,_⟩ := Tubes.pieces a (by omega) (by omega) hi
  have hcx := representative_cycle x
  refine ⟨hcx,?_⟩
  intro y hy
  have hn : y.val ∉ S.carrier ∪ NormalMapSpec.bd P.M := by
    rw [hl] at hy
    exact hy
  have hU : y.val ∉ unionTubes a := fun h => hn (.inl (by
    rw [hs,← se]; exact ⟨h,hv ▸ y.property⟩))
  have hyi : y.val ∈ interior V.carrier := by
    have sub : (unionTubes a)ᶜ ⊆ V.carrier := by rw [hv]; exact subset_closure
    apply interior_mono sub
    rw [closed.isOpen_compl.interior_eq]
    exact hU
  have ha : U.carrier ∪ NormalMapSpec.bd P.M ⊆ {y.val}ᶜ := by
    rintro z hz (rfl : z = y.val)
    exact hz.elim (fun h => hU (hu ▸ h)) (fun h => hn (.inr h))
  have hcy := relCycle_le (show L.carrier ⊆ {y}ᶜ from
    fun z hz e => hy ((show z = y from e) ▸ hz)) hcx
  have hp := relCycle_le ha (representative_cycle xU)
  apply (generator_iff _ _ hcy).mp
  have hp2 : relCycle {y.val}ᶜ (SmoothPDSpec.push (inclusion V) (2*k+1) x.val) := ex ▸ hp
  apply restrictGenerator V.carrier y hyi x.val hcy hp2
  apply (generator_iff _ _ hp2).mpr
  rw [← ex]
  apply (generator_iff _ _ hp).mp
  have hd := representative_difference xU cU he.symm
  have hc' := relCycle_le ha (representative_cycle cU)
  have eq := (cls_multiple _ _ _ hp hc' 1).mp (by
    rw [one_smul]
    obtain ⟨w,hw⟩ := hd
    exact ⟨w,fun s h t => ha (hw s h t)⟩)
  rw [eq,one_smul]
  apply (generator_iff _ _ hc').mpr
  rw [ec]
  exact (hf c hc).2 y.val (fun h => hn (.inr h))

open SimpleMaps SmoothPDSpec DeckSpec
open JointTopology.Homotopy P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec


section Affine
open P202Specs.SpheresDisks P202Specs.SingularChains

open Tubes.Dom Topology P202Specs.ComplexProjectiveRing P202.ComplexProjectiveRing

lemma embeddingLocal {n : ℕ} (hn : 1 ≤ n) {Z : Type} [TopologicalSpace Z] [T2Space Z]
    (f : C(StandardSimplex n,Z)) (hf : Function.Injective f)
    (u : StandardSimplex n) (hu : u ∉ (simplexPair n).subspace)
    (x : Z) (he : f u = x) (hw : Window n x)
    (F : subPair ({u}ᶜ : Set (StandardSimplex n)) ⟶ subPair ({x}ᶜ : Set Z))
    (hF : F.map.hom = f) :
    IsIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map F) := by
  subst x
  obtain ⟨e,he⟩ := P202.Topology.diskSimplexParametrization n
  letI : CompactSpace (StandardSimplex n) := e.compactSpace
  have emb := (f.continuous.isClosedEmbedding hf).isEmbedding
  let b : P202.Cellular.Disk n → R n := Subtype.val
  have hv : Window n (b (e.symm u)) :=
    ⟨univ,isOpen_univ,trivial,Subtype.val,isOpen_univ.isOpenEmbedding_subtypeVal⟩
  have hpos : ‖(e.symm u).val‖ < 1 := by
    rw [← he,e.apply_symm_apply]
    exact not_not.mp (fun h => hu ((P202.SpheresDisks.simplex_boundary_iff n u).mpr h))
  have hr : range b ∈ 𝓝 (b (e.symm u)) := by
    unfold b
    rw [Subtype.range_val]
    exact Metric.closedBall_mem_nhds_of_mem (by simpa [Metric.mem_ball] using hpos)
  have ht := transport hn IsEmbedding.subtypeVal (emb.comp e.isEmbedding) (e.symm u)
    hv (by simpa using hw) hr
  have hm : f u ∈ interior (range f) := by
    rw [mem_interior_iff_mem_nhds]
    simpa [range_comp,e.surjective.range_eq] using ht
  let r := emb.toHomeomorph
  let i : subPair ({u}ᶜ : Set (StandardSimplex n)) ≅ subPair ({r u}ᶜ : Set (range f)) :=
    { hom := ⟨TopCat.ofHom ⟨r,r.continuous⟩,fun _ h a => h (r.injective a)⟩
      inv := ⟨TopCat.ofHom ⟨r.symm,r.symm.continuous⟩,fun y h a =>
        h ((r.apply_symm_apply y).symm.trans (congrArg r (show r.symm y = u from a)))⟩
      hom_inv_id := PairMap.ext _ _ (by ext y : 1; exact r.symm_apply_apply y)
      inv_hom_id := PairMap.ext _ _ (by ext y : 1; exact r.apply_symm_apply y) }
  let H := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  haveI := localIso (range f) (r u) hm n
  have eq : F = i.hom ≫ localInclusion (range f) (r u) :=
    PairMap.ext _ _ (by ext y; exact DFunLike.congr_fun hF y)
  rw [eq,Functor.map_comp]
  exact (H.mapIso i ≪≫ asIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map
    (localInclusion (range f) (r u)))).isIso_hom

/-- Factor the Euclidean and manifold simplex maps through the same punctured simplex. Both second maps induce isomorphisms by invariance of domain and excision. -/
lemma simplexLocal {n : ℕ} (hn : 1 ≤ n) {Z : Type} [TopologicalSpace Z] [T2Space Z]
    (f : C(StandardSimplex n,Z)) (hf : Function.Injective f)
    (x : Z) (hw : Window n x) (u : StandardSimplex n) (he : f u = x)
    (h0 : positiveSimplexCoordinates n u = 0)
    (ha : MapsTo f (simplexPair n).subspace {x}ᶜ) :
    IsIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (TubeTarget.pm (f := f) ha)) := by
  have hu : u ∉ (simplexPair n).subspace := fun h => ha h he
  let g : C(StandardSimplex n,Fin n → ℝ) :=
    ⟨positiveSimplexCoordinates n,positiveSimplexCoordinates_continuous n⟩
  have hg : Function.Injective g := by
    intro a b hab
    have hd (i : Fin (n+1)) : a.weights i - b.weights i = a.weights 0 - b.weights 0 := by
      refine Fin.cases rfl (fun j => ?_) i
      have e : a.weights j.succ - a.weights 0 = b.weights j.succ - b.weights 0 :=
        congrFun hab j
      linarith
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hd i)
    rw [Finset.sum_sub_distrib,a.total_of_fintype,b.total_of_fintype,sub_self,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    have h' := (mul_eq_zero.mp h.symm).resolve_left (by positivity)
    exact Convexity.StdSimplex.ext (Finsupp.ext fun i => sub_eq_zero.mp ((hd i).trans h'))
  let j : simplexPair n ⟶ subPair ({u}ᶜ : Set (StandardSimplex n)) :=
    ⟨𝟙 _,fun a h e => hu ((show a = u from e) ▸ h)⟩
  let G : subPair ({u}ᶜ : Set (StandardSimplex n)) ⟶ subPair ({0}ᶜ : Set (Fin n → ℝ)) :=
    ⟨TopCat.ofHom g,fun a h e => h (hg ((show g a = 0 from e).trans h0.symm))⟩
  let F : subPair ({u}ᶜ : Set (StandardSimplex n)) ⟶ subPair ({x}ᶜ : Set Z) :=
    ⟨TopCat.ofHom f,fun a h e => h (hf ((show f a = x from e).trans he.symm))⟩
  let L : (Fin n → ℝ) ≃L[ℝ] R n := ContinuousLinearEquiv.ofFinrankEq (by simp [R])
  have w : Window n (0 : Fin n → ℝ) :=
    ⟨univ,isOpen_univ,trivial,L ∘ Subtype.val,
      L.toHomeomorph.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal⟩
  let H := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  haveI : IsIso (H.map G) := embeddingLocal hn g hg u hu 0 h0 w G rfl
  haveI : IsIso (H.map F) := embeddingLocal hn f hf u hu x he hw F rfl
  haveI : IsIso (H.map j ≫ H.map G) := by
    rw [← Functor.map_comp]
    exact positiveRealLocalSimplex_isIso n n
  haveI : IsIso (H.map j) := IsIso.of_isIso_comp_right _ (H.map G)
  have eq : TubeTarget.pm (f := f) ha = j ≫ F := PairMap.ext _ _ rfl
  rw [eq,Functor.map_comp]
  exact (asIso (H.map j) ≪≫ asIso (H.map F)).isIso_hom

lemma affineGenerator (n : ℕ) (k : ℤ) (hk : |k| = 1) :
    ∃ hc : relCycle (simplexPair n).subspace (affineChain ℤ n k),
      IsGenerator ℤ (cls _ _ hc) := by
  obtain ⟨hz,e,he⟩ := P202.SpheresDisks.simplexGenerator ℤ ℤ n
  have hc : relCycle (simplexPair n).subspace (affineChain ℤ n k) := by
    cases n with
    | zero => trivial
    | succ n =>
      change supported _ (integralD _ n _)
      rw [← quotient_zero,← quotient_boundary]
      have h := hz k
      rw [show ((n+1 : ℕ) : ℤ)-1 = (n : ℤ) by omega] at h
      exact h
  refine ⟨hc,?_⟩
  have h : e (cls _ _ hc) = k := he k
  rw [generator_zsmul]
  have hh : k * k = 1 := by
    rcases eq_or_eq_neg_of_abs_eq (hk.trans (abs_one (α := ℤ)).symm) with h|h <;> simp [h]
  constructor
  · intro i j hij
    have eq := congrArg e hij
    change e (i • cls _ _ hc) = e (j • cls _ _ hc) at eq
    erw [map_zsmul,map_zsmul,h,zsmul_eq_mul,zsmul_eq_mul] at eq
    simpa [mul_assoc,hh] using congrArg (· * k) eq
  · intro y
    refine ⟨e y * k,e.injective ?_⟩
    change e ((e y * k) • cls _ _ hc) = e y
    erw [map_zsmul,h,zsmul_eq_mul,mul_assoc,hh,mul_one]

lemma signedGenerator {Z : Type} [TopologicalSpace Z] {n : ℕ} (x : Z)
    (s : Simplex (TopCat.of Z) n) (k : ℤ) (hk : |k| = 1)
    (hf : MapsTo (simplexEquiv _ n s) (simplexPair n).subspace {x}ᶜ)
    (hi : IsIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map
      (TubeTarget.pm (f := simplexEquiv _ n s) hf)))
    (hc : relCycle {x}ᶜ (Finsupp.single s k)) :
    IsGenerator ℤ (cls _ _ hc) := by
  obtain ⟨ha,hg⟩ := affineGenerator n k hk
  let f := TubeTarget.pm (f := simplexEquiv _ n s) hf
  have eq : pushL f.map.hom n (affineChain ℤ n k) = Finsupp.single s k := by
    unfold pushL affineChain
    refine (P202.SingularChains.chainMap_single ℤ ℤ (TopCat.ofHom (simplexEquiv _ n s))
      n (affineSimplex n) k).trans ?_
    apply congrArg (fun t => Finsupp.single t k)
    apply (simplexEquiv (TopCat.of Z) n).injective
    rw [P202.SingularChains.simplexEquiv_postcomp,affineSimplex,Equiv.apply_symm_apply]
    rfl
  let g := (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map f
  haveI : IsIso g := hi
  have he : g (cls _ _ ha) = cls _ _ hc := by
    have hp : relCycle {x}ᶜ (pushL f.map.hom n (affineChain ℤ n k)) := by rwa [eq]
    refine (SmoothPD.Skeletal.cls_map f _ ha hp).trans ?_
    have aux (a b : ZChain Z n) (ha : relCycle {x}ᶜ a) (hb : relCycle {x}ᶜ b)
        (e : a = b) : cls _ a ha = cls _ b hb := by subst b; rfl
    exact aux _ _ hp hc eq
  rw [← he,generator_zsmul]
  rw [generator_zsmul] at hg
  have hb : Function.Bijective g := ⟨(ModuleCat.mono_iff_injective g).mp inferInstance,
    (ModuleCat.epi_iff_surjective g).mp inferInstance⟩
  have hcomp : (fun i : ℤ => i • g (cls _ _ ha)) =
      (fun v => g v) ∘ (fun i : ℤ => i • cls _ _ ha) :=
    funext fun i => (map_zsmul g.hom i _).symm
  exact (congrArg Function.Bijective hcomp).mpr (hb.comp hg)
end Affine

/-- The projected coordinate equations make the local simplex embedded and center its barycentre at the given interior point. Either orientation sign gives a generator. -/
lemma ambientFundamental {X : TopCat.{0}} {ξ : Oriented X} {n : ℕ}
    (P : Representative n ξ) (hn : 1 ≤ n) (c : TubeTarget.Cy (NormalMapSpec.bd P.M) n)
    (hc : PDSpec.cls c = P.z) : fundamental (NormalMapSpec.bd P.M) c.val := by
  have hcy := representative_cycle c
  refine ⟨hcy,?_⟩
  intro x hx
  obtain ⟨b,p,r,s,d,k,hr,hk,hder,hx',hproj,hd,a,e,ha,he,hae⟩ := P.fundamental x hx
  have hunit : |k| = 1 := by
    have h : |(k : ℝ)| = 1 := hk.symm ▸ P.o.unit x b
    exact_mod_cast h
  have hinj : Function.Injective (P202Specs.SingularChains.simplexEquiv (space P.M) n s) := by
    intro u v huv
    have h (i : Fin n) : u.weights i.succ = v.weights i.succ := by
      have h' := hproj u i
      rw [huv,hproj] at h'
      exact sub_left_inj.mp (mul_left_cancel₀ hr.ne' h'.symm)
    have h0 := u.total_of_fintype.trans v.total_of_fintype.symm
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at h0
    simp only [h,add_left_inj] at h0
    apply Convexity.StdSimplex.ext
    apply Finsupp.ext
    intro i
    exact Fin.cases h0 h i
  have center (t : StandardSimplex n)
      (ht : P202Specs.SingularChains.simplexEquiv (space P.M) n s t = x) :
      ∀ j, t.weights j = 1 / ((n : ℝ)+1) := by
    have h (j : Fin n) : t.weights j.succ = 1 / ((n : ℝ)+1) := by
      have eq := hproj t j
      rw [ht,sub_self,map_zero] at eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left hr.ne')
    have h0 := t.total_of_fintype
    rw [Fin.sum_univ_succ] at h0
    simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h0
    have ha : ∀ j, t.weights j = 1 / ((n : ℝ)+1) := by
      refine Fin.cases ?_ h
      have hh : ((n : ℝ)+1) * (1 / ((n : ℝ)+1)) = 1 := by field_simp
      linarith
    exact ha
  have avoids : MapsTo (P202Specs.SingularChains.simplexEquiv (space P.M) n s)
      (P202Specs.SpheresDisks.simplexPair n).subspace {x}ᶜ := by
    rintro t ⟨i,hi⟩ (ht : P202Specs.SingularChains.simplexEquiv _ _ s t = x)
    have pos : 0 < 1 / ((n : ℝ)+1) := by positivity
    exact pos.ne' ((center t ht i).symm.trans hi)
  have iso : IsIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map
      (TubeTarget.pm (f := P202Specs.SingularChains.simplexEquiv _ n s) avoids)) := by
    obtain ⟨u,hu⟩ := hx'
    have hw : Tubes.Dom.Window n x := by
      apply (congrArg (fun d => Tubes.Dom.Window d x) P.dim).mp
      exact Tubes.Dom.chartInterior P.M.model x
        ((P.M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx)
    apply simplexLocal hn _ hinj x hw u hu _ avoids
    funext j
    change u.weights j.succ - u.weights 0 = 0
    rw [center u hu,center u hu,sub_self]
  have hg : IsGenerator ℤ (cls {x}ᶜ _ (representative_cycle e)) := by
    apply (generator_iff _ _ (representative_cycle e)).mpr
    rw [he]
    have hce := representative_cycle e
    rw [he] at hce
    exact (generator_iff _ _ hce).mp (signedGenerator x s k hunit avoids iso hce)
  have eq := (cls_multiple _ _ _ (representative_cycle a) (representative_cycle e) 1).mp
    (by rw [one_smul]; exact representative_difference a e hae)
  rw [one_smul] at eq
  rw [← eq] at hg
  have sub : NormalMapSpec.bd P.M ⊆ {x}ᶜ :=
    fun z hz h => hx ((show z = x from h) ▸ hz)
  have hca := relCycle_le sub hcy
  have diff := representative_difference c d (hc.trans hd.symm)
  have eq' := (cls_multiple _ _ _ hca (representative_cycle a) 1).mp (by
    rw [one_smul,ha]
    obtain ⟨w,hw⟩ := diff
    exact ⟨w,fun t ht i => sub (hw t ht i)⟩)
  apply (generator_iff _ _ hca).mp
  rw [eq',one_smul]
  exact hg

open SmoothManifolds.ModelData SmoothManifolds.AtlasData Structures TOP05.Collars

open Subdivision Subdivision.Common Triangulations TubeAdapted
open scoped ContDiff Manifold Topology

section Local
variable {M : Manifold} [CWStructure M] (V : Subcomplex M) (d : ℕ) (B : Set V)

def AdaptedChart (c : ModelChart (d+1) .halfSpace V) : Prop :=
  ∀ z ∈ c.source,
    (z ∈ B ↔ (c z).val ∈ SmoothManifolds.BoundaryData.modelFace (d+1) .halfSpace) ∧
    Both (TOP05.Collars.coords c) (extChartAt M.model z.val ∘ (inclusion V)) z

lemma adaptedAtlas (cover : ∀ x : V, ∃ c, AdaptedChart V d B c ∧ x ∈ c.source) :
    IsContDiffAtlas ⊤ {c | AdaptedChart V d B c} := by
  apply atlas_of_extends _ cover
  intro e he c hc x hx h
  exact (((he x hx).2.trans (hc x h).2.symm).1.change)

lemma embeddingOfBoth {W D : Manifold} (j : W → D) (hj : Topology.IsEmbedding j)
    (a : ∀ x, Both (extChartAt W.model x) (extChartAt D.model (j x) ∘ j) x) :
    Embedding W D j ∧ Restriction.LocalInverse W D j := by
  have aux (x : W) : ContMDiffAt W.model D.model ∞ j x ∧
      Function.Injective (mfderiv W.model D.model j x) := by
    obtain ⟨⟨g,hg,eg⟩,⟨p,hp,ep⟩⟩ := a x
    let E := extChartAt D.model (j x) ∘ j
    have hs : ContMDiffAt W.model 𝓘(ℝ,Euclidean D.dim) ∞ E x := by
      have h := hg.self_of_nhds.contMDiffAt.comp x
        (contMDiffAt_extChartAt (I := W.model) (x := x))
      exact h.congr_of_eventuallyEq (Filter.EventuallyEq.symm eg)
    have hi : Function.Injective (mfderiv W.model 𝓘(ℝ,Euclidean W.dim)
        (extChartAt W.model x) x) := by
      rw [mfderiv_extChartAt_self]
      exact Function.injective_id
    have hr := recover_diff (W := W) hs hi p hp.self_of_nhds (Filter.EventuallyEq.symm ep)
    exact chart_criterion D (f := j) (x := x) hj.continuous.continuousAt
      (chart_mem_atlas (CSpace D) _) (mem_chart_source _ _) hs
      (Filter.Eventually.of_forall fun y => (D.inclusion _).symm) hr
  refine ⟨⟨⟨fun x => (aux x).1,fun x => (aux x).2⟩,hj⟩,?_⟩
  intro x
  refine ⟨_,chart_mem_atlas (CSpace D) (j x),mem_chart_source _ _,?_⟩
  have eq : ⇑(extChartAt D.model (j x)) = TOP05.Collars.coords (chartAt (CSpace D) (j x)) :=
    funext fun y => D.inclusion _
  rw [← eq]
  exact (a x).2.change

end Local

/-- Atlas and triangulation on the specified carrier and CW structure. -/
def Presented {Z : Type} [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [CWStructure Z] (d : ℕ) (L : Subcomplex Z) : Prop :=
  ∃ (A : Set (ModelChart (d+1) .halfSpace Z)) (ha : IsContDiffAtlas ⊤ A)
    (R : Subdivision.Tri Z),
    (∀ e ∈ A, ∀ z ∈ e.source,
      z ∈ L.carrier ↔ (e z).val ∈ SmoothManifolds.BoundaryData.modelFace (d+1) .halfSpace) ∧
    SmoothTriangulation (patches (fromAtlas (lastModel d) (fun _ => rfl) A ha).presentation.smoothStructure.val)
      R.K R.h

/-- Build the exterior manifold from local charts, then restrict the ambient triangulation with the given subcomplex cell labels. -/
lemma presentOfCharts {M : Manifold} [CWStructure M] (P : Tri M) (V : Subcomplex M)
    {d : ℕ} (dim : M.dim = d+1) (L : Subcomplex V)
    (hp : SmoothTriangulation (patches M.presentation.smoothStructure.val) P.K P.h)
    (cover : ∀ x : V, ∃ c, AdaptedChart V d L.carrier c ∧ x ∈ c.source) :
    Presented d L := by
  let A := {c | AdaptedChart V d L.carrier c}
  have ha := adaptedAtlas V d L.carrier cover
  let W := fromAtlas (lastModel d) (fun _ => rfl) A ha
  let j : W → M := Subtype.val
  letI : ChartedSpace (CSpace W) V := W.charts
  have both : ∀ x : W, Both (extChartAt W.model x) (extChartAt M.model (j x) ∘ j) x := by
    intro x
    have he : AdaptedChart V d L.carrier (chartAt (CSpace W) x) :=
      chart_mem_atlas (CSpace W) x
    have eq : ⇑(extChartAt W.model x) = TOP05.Collars.coords (chartAt (CSpace W) x) :=
      funext fun y => W.inclusion _
    rw [eq]
    exact (he x (mem_chart_source (CSpace W) x)).2
  obtain ⟨emb,loc⟩ := embeddingOfBoth j Topology.IsEmbedding.subtypeVal both
  have inv := Restriction.inverse_charts (M := W) (D := M) dim emb loc
  refine ⟨A,ha,restrictTri P V,fun e he z hz => (he z hz).1,?_⟩
  apply (regular_restriction (M := W) (D := M) (N := part P V)
    (part_homeo P V).choose j P.h ⟨P.finite,hp⟩ (fun _ h => h.1) _ inv).2
  intro x
  let h := (part_homeo P V).choose
  exact ((part_homeo P V).choose_spec (h x)).symm.trans (congrArg Subtype.val (h.symm_apply_apply x))

lemma simpleOfPresented {Z : Type} [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [CompactSpace Z] [cw : CWStructure Z] {d : ℕ} {L : Subcomplex Z}
    (hp : Presented d L) (x : TubeTarget.Cy L.carrier (d+1))
    (hx : fundamental L.carrier x.val) : simplePair L (d+1) (PDSpec.cls x) := by
  obtain ⟨A,ha,R,hb,ht⟩ := hp
  let M := fromAtlas (lastModel d) (fun _ => rfl) A ha
  have eq : L.carrier = M.model.boundary M := by
    rw [Assembly.boundary_eq]
    ext z
    obtain ⟨e,he,hz⟩ := ha.1 z
    exact (hb e he z hz).trans ((fromAtlas_boundary (lastModel d) (fun _ => rfl)
      A ha he hz).symm)
  letI : CompactSpace M := inferInstanceAs (CompactSpace Z)
  let B : SimpleSpec.SmoothPair M (M.model.boundary M) :=
    ⟨inferInstance,R.V,R.K,R.finite,R.h,ht,cw,R.cells,R.interiors,L,eq⟩
  exact SmoothPD.smooth M B x ((congrArg (fun B : Set Z => fundamental B x.val) eq).mp hx)

open Topology Filter SmoothManifolds.BoundaryData
section Patch
variable {M : Manifold} [CWStructure M] {V : Subcomplex M} {d : ℕ} {B : Set V}
    {Y : Type} [TopologicalSpace Y]

lemma liftChart (f : Y → V) (hf : IsOpenEmbedding f) (g : Y → Half d)
    (hg : IsOpenEmbedding g) (hB : ∀ y, f y ∈ B ↔ (g y).val (Fin.last d) = 0)
    (sm : ∀ y, Both (fun z => (g z).val)
      (extChartAt M.model (f y).val ∘ inclusion V ∘ f) y) (y : Y) :
    ∃ c, AdaptedChart V d B c ∧ f y ∈ c.source := by
  letI : Nonempty Y := ⟨y⟩
  letI : Nonempty (Half d) := ⟨g y⟩
  let e := (hg.toOpenPartialHomeomorph g).lift_openEmbedding hf
  have eq (z : Y) : e (f z) = g z := by
    unfold e
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    rfl
  refine ⟨e,?_,⟨y,trivial,rfl⟩⟩
  rintro _ ⟨z,_,rfl⟩
  rw [eq]
  refine ⟨hB z,?_⟩
  apply Both.descend (hf.map_nhds_eq z)
  apply Both.trans _ (sm z)
  exact Both.eq (Eventually.of_forall fun w => congrArg Subtype.val (eq w))

lemma restrictOpen {X : Type} [TopologicalSpace X] {f : Y → X}
    (hf : IsOpenEmbedding f) {S : Set X} {T : Set Y} (e : ∀ y, y ∈ T ↔ f y ∈ S) :
    IsOpenEmbedding (fun y : T => (⟨f y.val,(e _).mp y.property⟩ : S)) := by
  refine ⟨(hf.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ _,?_⟩
  have hr : range (fun y : T => (⟨f y.val,(e _).mp y.property⟩ : S)) =
      Subtype.val ⁻¹' range f := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩; exact ⟨y.val,rfl⟩
    · rintro ⟨y,hy⟩
      exact ⟨⟨y,(e _).mpr (hy.symm ▸ x.property)⟩,Subtype.ext hy⟩
  rw [hr]
  exact hf.isOpen_range.preimage continuous_subtype_val

lemma halfChart (f : Y → M) (hf : IsOpenEmbedding f) (g : Y → Euclidean (d+1))
    (hg : IsOpenEmbedding g) (hv : ∀ y, f y ∈ V.carrier ↔ 0 ≤ g y (Fin.last d))
    (hB : ∀ y (hy : f y ∈ V.carrier), (⟨f y,hy⟩ : V) ∈ B ↔ g y (Fin.last d) = 0)
    (sm : ∀ y, Both g (extChartAt M.model (f y) ∘ f) y)
    (x : V) (y : Y) (hy : f y = x.val) :
    ∃ c, AdaptedChart V d B c ∧ x ∈ c.source := by
  let T := f ⁻¹' V.carrier
  let p : T → V := fun z => ⟨f z.val,z.property⟩
  let q : T → Half d := fun z => ⟨g z.val,(hv _).mp z.property⟩
  have op : IsOpenEmbedding p := restrictOpen hf (fun _ => Iff.rfl)
  have oq : IsOpenEmbedding q := restrictOpen hg (S := modelSet (d+1) .halfSpace) hv
  let z : T := ⟨y,show f y ∈ V.carrier by rw [hy]; exact x.property⟩
  rw [← show p z = x from Subtype.ext hy]
  exact liftChart p op q oq (fun t => hB _ t.property)
    (fun t => (sm t.val).pull (p := Subtype.val) (y := t) continuous_subtype_val.continuousAt) z

end Patch

section Seam
open Enlargement Metric
variable {M : Manifold} {m k : ℕ} {a : Fin m → Tube M (k+1) (k+1)}

/-- Enlarge the disjoint tubes inside disjoint open sets avoiding the old boundary. -/
lemma exteriorBands [CompactSpace M] (dim : M.dim = 2*k+1)
    (hi : Function.Injective (fun u : Fin m × Face (k+1) (k+1) => attach (a u.1) u.2)) :
    ∃ P : Enlargement M id a ∅, ∀ i, Disjoint (P.region i) (NormalMapSpec.bd M) := by
  let T (i : Fin m) := range (attach (a i))
  have hc (i) : IsClosed (T i) := (isCompact_range (a i).embedded.continuous).isClosed
  have pair : Pairwise (fun i l => Disjoint (𝓝ˢ (T i)) (𝓝ˢ (T l))) := by
    intro i l ne
    apply disjoint_nhdsSet_nhdsSet (hc i) (hc l)
    apply disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
    exact ne (congrArg Prod.fst (@hi (i,p) (l,q) hq.symm))
  obtain ⟨U,ou,du⟩ := Pairwise.exists_mem_filter_basis_of_disjoint
    (l := fun i => 𝓝ˢ (T i)) pair (fun i => hasBasis_nhdsSet (T i))
  have op : IsOpen (NormalMapSpec.bd M)ᶜ :=
    (M.model.isClosed_boundary (n := ∞) (by simp)).isOpen_compl
  obtain ⟨_,_,_,_,_,_,dis,_⟩ := Tubes.pieces a (by omega) (by omega) hi
  choose f q r hr agree good using fun i =>
    enlargedTube dim (a i) ((ou i).1.inter op)
      (fun p => ⟨(ou i).2 (mem_range_self p),fun h =>
        disjoint_left.mp dis h ⟨(i,p),rfl⟩⟩)
  refine ⟨⟨∅,isOpen_empty,Subset.rfl,fun i => U i ∩ (NormalMapSpec.bd M)ᶜ,
    fun i => (ou i).1.inter op,fun _ => by simp,
    fun i l ne => (du ne).mono inter_subset_left inter_subset_left,f,q,r,hr,agree,good⟩,?_⟩
  exact fun _ => disjoint_left.mpr fun _ h => h.2

variable (P : Enlargement M id a ∅) (i : Fin m)

lemma bandAmbient (z : Base k × Band) (hi : P.band i z ∉ NormalMapSpec.bd M) :
    Both encode (extChartAt M.model (P.band i z) ∘ P.band i) z := by
  let y := P.band i z
  let e := extChartAt M.model y
  have ey : y ∈ e.source := mem_extChartAt_source y
  have ht : e.target ∈ 𝓝 (e y) :=
    mem_interior_iff_mem_nhds.mp ((M.model.isInteriorPoint_iff.mp
      ((M.model.isInteriorPoint_iff_not_isBoundaryPoint y).mpr hi)))
  obtain ⟨val,_,sm,inv⟩ := P.bandCoordinates i z
  constructor
  · refine ⟨e ∘ P.enter i,?_,Eventually.of_forall fun w => congrArg e (P.bandCoordinates i w).1⟩
    have mem : P.enter i (encode z) ∈ e.source := val.symm ▸ ey
    filter_upwards [sm,sm.self_of_nhds.continuousAt.eventually
      ((isOpen_extChartAt_source (I := M.model) y).eventually_mem mem)] with w hw ew
    have ce : ContMDiffAt M.model 𝓘(ℝ,Euclidean M.dim) ∞ e (P.enter i w) :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source M.model]; exact ew)
    exact (ce.comp w hw).contDiffAt
  refine ⟨P.leave i ∘ e.symm,?_,?_⟩
  · have t : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      have h := ((continuousOn_extChartAt_symm y).continuousAt ht).tendsto
      rwa [show e.symm (e y) = y from e.left_inv ey] at h
    filter_upwards [t.eventually inv,eventually_eventually_nhds.mpr ht] with w hw ew
    have ce : ContMDiffAt 𝓘(ℝ,Euclidean M.dim) M.model ∞ e.symm w :=
      (contMDiffOn_extChartAt_symm y).contMDiffAt ew
    exact (hw.comp w ce).contDiffAt
  filter_upwards [(P.band_open i).continuous.continuousAt.eventually
    ((isOpen_extChartAt_source (I := M.model) y).eventually_mem ey)] with w hw
  exact (congrArg (P.leave i) (e.left_inv hw)).trans (P.bandCoordinates i w).2.1

end Seam

section Position
open Enlargement Metric
variable {M : Manifold} {m k : ℕ} {a : Fin m → Tube M (k+1) (k+1)}
    (P : Enlargement M id a ∅) (i : Fin m)

/-- The signed collar parameter is nonnegative exactly on the exterior and vanishes exactly along the seam. -/
lemma bandPosition (dim : M.dim = 2*k+1)
    (hi : Function.Injective (fun u : Fin m × Face (k+1) (k+1) => attach (a u.1) u.2))
    (z : Base k × Band) :
    (P.band i z ∈ exterior a ↔ 0 ≤ z.2.val) ∧
    (P.band i z ∈ seam a ↔ z.2.val = 0) := by
  let v : PairSpace k := (z.1.1.val,P.radius i z.2 • z.1.2.val)
  have nv : ‖v.2‖ = P.radius i z.2 := by
    simp [v,norm_smul,Real.norm_eq_abs,abs_of_pos (P.radius_bounds i z.2).1,
      mem_sphere_zero_iff_norm.mp z.1.2.property]
  have eq : P.q i (P.band i z) = v :=
    (P.regular i v (mem_sphere_zero_iff_norm.mp z.1.1.property)
      (nv.trans_lt (P.radius_bounds i z.2).2)).2.1
  have upper (hh : P.band i z ∈ unionTubes a) : P.radius i z.2 ≤ 1 := by
    obtain ⟨⟨l,p⟩,he⟩ := hh
    have hp : P.f l (includeFace p) = P.band i z := (P.agrees l p).trans he
    have hn : ‖(includeFace p).2‖ ≤ 1 := by change ‖p.2.val‖ ≤ 1; simpa only [mem_closedBall,dist_zero_right] using p.2.property
    obtain ⟨hl,hq,_⟩ := P.regular l (includeFace p) (mem_sphere_zero_iff_norm.mp p.1.property)
      (hn.trans_lt (P.larger l))
    rw [hp] at hl hq
    have il : i = l := by
      by_contra ne
      exact disjoint_left.mp (P.separate i l ne) (P.band_into i z) hl
    subst l
    rwa [← nv,← eq,hq]
  obtain ⟨_,_,cov,se,_,_,_,test⟩ := Tubes.pieces a (by omega) (by omega) hi
  have pos := P.width_pos i
  rw [← se,mem_inter_iff]
  by_cases le : P.radius i z.2 ≤ 1
  · let p : Face (k+1) (k+1) := (z.1.1,⟨v.2,by simpa [mem_closedBall] using nv.trans_le le⟩)
    have he : P.band i z = attach (a i) p := P.agrees i p
    have hu : P.band i z ∈ unionTubes a := ⟨(i,p),he.symm⟩
    have ht : P.band i z ∈ exterior a ↔ P.radius i z.2 = 1 := by
      rw [he,test,dist_zero_right]
      exact iff_of_eq (congrArg (· = (1:ℝ)) nv)
    rw [ht,and_iff_right hu]
    unfold radius at *
    constructor <;> constructor <;> intro h <;> nlinarith
  have out : P.band i z ∉ unionTubes a := fun h => le (upper h)
  have ext := (show P.band i z ∈ unionTubes a ∪ exterior a by rw [cov]; trivial).resolve_left out
  have ht : 0 < z.2.val := by unfold radius at le; nlinarith
  simp [out,ext,ht.le,ht.ne']

end Position

open Enlargement in
lemma seamPatch {M : Manifold} [CWStructure M] {m k : ℕ} {a : Fin m → Tube M (k+1) (k+1)}
    (P : Enlargement M id a ∅) (away : ∀ i, Disjoint (P.region i) (NormalMapSpec.bd M))
    (dim : M.dim = 2*k+1)
    (hi : Function.Injective (fun u : Fin m × Face (k+1) (k+1) => attach (a u.1) u.2))
    (V : Subcomplex M) (hv : V.carrier = exterior a)
    (x : V) (hx : x.val ∈ seam a) :
    ∃ c, AdaptedChart V (2*k) ((inclusion V) ⁻¹' (seam a ∪ NormalMapSpec.bd M)) c ∧
      x ∈ c.source := by
  obtain ⟨⟨i,b⟩,he⟩ := hx
  obtain ⟨c,hc,hboth⟩ := baseNice b
  let Y := ↥c.source × Band
  let j : Y → Base k × Band := Prod.map Subtype.val id
  have oj : IsOpenEmbedding j := c.open_source.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  let f := P.band i ∘ j
  let g : Y → Euclidean (2*k+1) := fun z => joinTime (c z.1.val,z.2.val)
  have og : IsOpenEmbedding g := (joinHomeo (2*k)).isOpenEmbedding.comp
    ((c.open_target.isOpenEmbedding_subtypeVal.comp c.toHomeomorphSourceTarget.isOpenEmbedding).prodMap
      isOpen_Ioo.isOpenEmbedding_subtypeVal)
  let y : Y := (⟨b,hc⟩,⟨0,by norm_num⟩)
  have val : f y = x.val := (P.collar_zero i b).trans he
  have last (z : Y) : g z (Fin.last (2*k)) = z.2.val := by simp [g,joinTime]
  have interiorV (z : Y) : f z ∉ NormalMapSpec.bd M :=
    fun h => disjoint_left.mp (away i) (P.band_into i (j z)) h
  refine halfChart f ((P.band_open i).comp oj) g og ?_ ?_ ?_ x y val
  · intro z
    rw [hv,last]
    exact (bandPosition P i dim hi (j z)).1
  · intro z hz
    change f z ∈ seam a ∪ NormalMapSpec.bd M ↔ _
    rw [mem_union,or_iff_left (interiorV z),last]
    exact (bandPosition P i dim hi (j z)).2
  intro z
  let u : Y → Euclidean (2*k) × ℝ := fun w => (c w.1.val,w.2.val)
  have hgu : Both g u z := by
    let l : Euclidean (2*k+1) → Euclidean (2*k) × ℝ :=
      fun v => (Fin.init v,v (Fin.last (2*k)))
    have cl : ContDiff ℝ ∞ l :=
      (contDiff_pi.mpr (fun i : Fin (2*k) => contDiff_apply ℝ (fun _ : Fin (2*k+1) => ℝ) i.castSucc)).prodMk (contDiff_apply ℝ (fun _ : Fin (2*k+1) => ℝ) _)
    exact ⟨Step.reg cl (Eventually.of_forall fun w => (joinHomeo _).symm_apply_apply (u w)),
      Step.reg (joinTime_smooth _) (Eventually.of_forall fun _ => rfl)⟩
  exact hgu.trans (((hboth (j z) z.1.property).trans
    (bandAmbient P i (j z) (interiorV z))).pull (p := j) (y := z) oj.continuous.continuousAt)

lemma halfModelPatch {n d : ℕ} {r : SmoothManifolds.ModelKind} (dim : n = d+1)
    (x : ModelSpace n r) :
    ∃ e : OpenPartialHomeomorph (ModelSpace n r) (Half d), x ∈ e.source ∧
    ∀ y ∈ e.source, (y.val ∈ modelFace n r ↔ (e y).val (Fin.last d) = 0) ∧
      Both (fun t => (e t).val) Subtype.val y := by
  subst n
  cases r with
  | halfSpace =>
    exact ⟨OpenPartialHomeomorph.refl _,trivial,fun _ _ =>
      ⟨Iff.rfl,Both.eq (Eventually.of_forall fun _ => rfl)⟩⟩
  | euclidean =>
    let v : Euclidean (d+1) := fun _ => 1 - x.val (Fin.last d)
    let g : ModelSpace (d+1) .euclidean → Euclidean (d+1) := fun y => y.val + v
    have og : IsOpenEmbedding g := (Homeomorph.addRight v).isOpenEmbedding.comp
      isOpen_univ.isOpenEmbedding_subtypeVal
    let S := {y | 0 < g y (Fin.last d)}
    have os : IsOpen S := isOpen_lt continuous_const ((continuous_apply _).comp og.continuous)
    have xs : x ∈ S := by simp [S,g,v]
    let h : S → Half d := fun y => ⟨g y.val,(show 0 < g y.val (Fin.last d) from y.property).le⟩
    have om := og.comp os.isOpenEmbedding_subtypeVal
    have oh : IsOpenEmbedding h :=
      ⟨om.isEmbedding.codRestrict _ (fun y => (h y).property),
        (om.isOpenMap.codRestrict (fun y => (h y).property)).isOpen_range⟩
    letI : Nonempty S := ⟨⟨x,xs⟩⟩
    letI : Nonempty (Half d) := ⟨h ⟨x,xs⟩⟩
    let e := (oh.toOpenPartialHomeomorph h).lift_openEmbedding os.isOpenEmbedding_subtypeVal
    have eq (y : S) : (e y.val).val = g y.val := by
      unfold e
      rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
      rfl
    refine ⟨e,⟨⟨x,xs⟩,trivial,rfl⟩,?_⟩
    rintro _ ⟨y,_,rfl⟩
    have pos : 0 < g y.val (Fin.last d) := y.property
    refine ⟨by rw [eq]; simp [modelFace,pos.ne'],?_,?_⟩
    · apply Step.reg (g := fun t => t - v) (contDiff_id.sub contDiff_const)
      filter_upwards [os.mem_nhds y.property] with z hz
      exact (congrArg (· - v) (eq ⟨z,hz⟩)).trans (add_sub_cancel_right z.val v)
    · apply Step.reg (g := fun t => t + v) (contDiff_id.add contDiff_const)
      filter_upwards [os.mem_nhds y.property] with z hz
      exact (eq ⟨z,hz⟩).symm

/-- Away from the tubes, retain ambient charts. Translate Euclidean charts into the interior of the half-space. -/
lemma oldPatch {M : Manifold} [CWStructure M] {m k : ℕ} {a : Fin m → Tube M (k+1) (k+1)}
    (dim : M.dim = 2*k+1)
    (hi : Function.Injective (fun u : Fin m × Face (k+1) (k+1) => attach (a u.1) u.2))
    (V : Subcomplex M) (hv : V.carrier = exterior a)
    (x : V) (hx : x.val ∉ seam a) :
    ∃ c, AdaptedChart V (2*k) ((inclusion V) ⁻¹' (seam a ∪ NormalMapSpec.bd M)) c ∧
      x ∈ c.source := by
  obtain ⟨closed,_,_,se,_⟩ := Tubes.pieces a (by omega) (by omega) hi
  have out : x.val ∉ unionTubes a :=
    fun h => hx (se.subset ⟨h,hv ▸ x.property⟩)
  let c := chartAt (CSpace M) x.val
  have xc := mem_chart_source (CSpace M) x.val
  obtain ⟨e,xe,reg⟩ := halfModelPatch dim (c x.val)
  let S := (unionTubes a)ᶜ ∩ (c.trans e).source
  have os : IsOpen S := closed.isOpen_compl.inter (c.trans e).open_source
  have sub : S ⊆ V.carrier := by
    rw [hv]
    exact inter_subset_left.trans subset_closure
  let f : S → V := fun z => ⟨z.val,sub z.property⟩
  have of' : IsOpenEmbedding f :=
    ⟨os.isOpenEmbedding_subtypeVal.isEmbedding.codRestrict _ (fun z => sub z.property),
      (os.isOpenEmbedding_subtypeVal.isOpenMap.codRestrict (fun z => sub z.property)).isOpen_range⟩
  let j : S → (c.trans e).source := fun z => ⟨z.val,z.property.2⟩
  have oj : IsOpenEmbedding j :=
    ⟨os.isOpenEmbedding_subtypeVal.isEmbedding.codRestrict _ (fun z => z.property.2),
      (os.isOpenEmbedding_subtypeVal.isOpenMap.codRestrict (fun z => z.property.2)).isOpen_range⟩
  let g : S → Half (2*k) := fun z => e (c z.val)
  have og : IsOpenEmbedding g := (c.trans e).open_target.isOpenEmbedding_subtypeVal.comp
    ((c.trans e).toHomeomorphSourceTarget.isOpenEmbedding.comp oj)
  let y : S := ⟨x.val,out,xc,xe⟩
  have ex : x = f y := Subtype.ext rfl
  rw [ex]
  refine liftChart f of' g og ?_ ?_ y
  · intro z
    have hn : z.val ∉ seam a := fun h => z.property.1 (se.symm.subset h).1
    change z.val ∈ seam a ∪ M.model.boundary M ↔ _
    rw [mem_union,or_iff_right hn,Assembly.boundary_eq]
    exact (SmoothManifolds.intrinsicBoundary_iff_chart M.presentation c
      (M.compatible (chart_mem_atlas _ _)) z.val z.property.2.1).trans (reg _ z.property.2.2).1
  intro z
  have cont : ContinuousAt (c ∘ (Subtype.val : S → M)) z :=
    (c.continuousAt z.property.2.1).comp continuous_subtype_val.continuousAt
  have h := ((reg _ z.property.2.2).2.pull (p := c ∘ (Subtype.val : S → M)) (y := z) cont)
  have h' := compatibleBoth (D := M) (c := c) (d := chartAt (CSpace M) z.val)
    (M.compatible (chart_mem_atlas _ _)) (M.compatible (chart_mem_atlas _ _))
    z.property.2.1 (mem_chart_source _ _)
  apply Both.trans h
  apply Both.trans (h'.pull (p := Subtype.val) (y := z) continuous_subtype_val.continuousAt)
  exact Both.eq (Eventually.of_forall fun w => (M.inclusion _).symm)

theorem simple : CutExteriorCapSpec.simple := by
  intro Y _ _ _ _ X ξ k m hk hm A Q z hz hd hq P a v hv hQ hi g h hg deg J hJ hbd T
  letI := T.cw
  intro fin U S V hu hs he
  letI := subcomplexCWStructure V
  intro L hl
  intro n F
  intro x hr b w hw R hR orient c d _ H K M C D r s E
  have hf := ambientFundamental P (by omega)
  rw [T.carrier] at hl
  have hx := restrictedFundamental P a hi U S V hu hs he L hl x hr hf
  letI : CompactSpace P.M := P.compact
  letI : CompactSpace V := isCompact_iff_compactSpace.mp
    (show IsCompact V.carrier by rw [he]; exact isClosed_closure.isCompact)
  have cover : ∀ y : V, ∃ c, AdaptedChart V (2*k) L.carrier c ∧ y ∈ c.source := by
    rw [hl,hs]
    intro y
    by_cases hy : y.val ∈ seam a
    · obtain ⟨p,away⟩ := exteriorBands P.dim hi
      exact seamPatch p away P.dim hi V he y hy
    exact oldPatch P.dim hi V he y hy
  let W : Tri P.M := ⟨T.V,T.K,T.finite,T.h,T.cells,T.interiors⟩
  have atlasV := presentOfCharts W V P.dim L T.smooth cover
  have hp := simpleOfPresented atlasV x hx
  exact KernelDuality.Faces.cover_simple (X := TopCat.of V) (Y := TopCat.of Y)
    L n (PDSpec.cls x) F b hp R L (.inl ⟨hR,rfl⟩) orient c d H K r s E w x rfl hw

end IndexGeometry.TOP08.CutExteriorCap
