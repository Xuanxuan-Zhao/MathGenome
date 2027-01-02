import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CutExteriorClass
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Tubes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TubeTarget

noncomputable section
namespace IndexGeometry.TOP08.CutExteriorClass
open TubeTarget LocalSpec.Singular P202Specs.SingularChains P202Specs.RelativeSingularChains
open CategoryTheory HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

private lemma liftCyclesAlong {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : C ⟶ D) (n : ℕ) [IsIso (homologyMap f (n+1))]
    (y : D.X (n+1)) (hy : D.d (n+1) n y = 0) :
    ∃ (x : C.X (n+1)) (w : D.X (n+2)),
      C.d (n+1) n x = 0 ∧ D.d (n+2) (n+1) w = y - f.f (n+1) x := by
  let z := D.cyclesMk y n (by simp) hy
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective (homologyMap f (n+1))).mp
    inferInstance (D.homologyπ _ z)
  obtain ⟨b,rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ (n+1))).mp inferInstance a
  have hz : D.homologyπ _ (z - cyclesMap f (n+1) b) = 0 := by
    rw [map_sub,sub_eq_zero,← ModuleCat.comp_apply,← homologyπ_naturality,ModuleCat.comp_apply]
    exact ha.symm
  have bw := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ
    (D.sc (n+1)) _).mp hz
  change ∃ w, D.d ((ComplexShape.down ℕ).prev (n+1)) (n+1) w = D.iCycles (n+1) (z - cyclesMap f (n+1) b) at bw
  rw [show (ComplexShape.down ℕ).prev (n+1) = n+2 by simp] at bw
  obtain ⟨w,hw⟩ := bw
  refine ⟨C.iCycles _ b,w,ConcreteCategory.congr_hom (C.iCycles_d (n+1) n) b,?_⟩
  change D.d (n+2) (n+1) w = D.iCycles (n+1) (z - cyclesMap f (n+1) b) at hw
  rw [hw,map_sub,← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply]
  exact congrArg (fun t => t - f.f (n+1) (C.iCycles _ b)) (D.i_cyclesMk y n (by simp) hy)

private lemma excise {X : Type} [TopologicalSpace X] (A Z : Set X)
    (hc : closure Z ⊆ interior A) {n : ℕ} (c : Cy A (n+1)) :
    let j : C(↥(Zᶜ),X) := ⟨Subtype.val,continuous_subtype_val⟩
    ∃ x : Cy (j ⁻¹' A) (n+1), PDSpec.cls c =
      PDSpec.cls (send (show Set.MapsTo j (j ⁻¹' A) A from fun _ h => h) x) := by
  intro j
  let D : P202Specs.Excision.Data := ⟨pair A,Z,
    subset_closure.trans (hc.trans interior_subset),hc⟩
  have := P202.Excision.isomorphism ℤ D (n+1)
  have hj : Set.MapsTo j (j ⁻¹' A) A := fun _ h => h
  obtain ⟨x,w,hx,hw⟩ := liftCyclesAlong (relativeMap (chainFunctor ℤ ℤ) D.inclusion)
    n (π (TopCat.of X) A _ c.val) (closed c)
  obtain ⟨u,hu⟩ := FlagCap.proj_surj (j ⁻¹' A) (n+1) x
  change π (TopCat.of ↥(Zᶜ)) (j ⁻¹' A) (n+1) u = x at hu
  have cu : u ∈ Cy (j ⁻¹' A) (n+1) := by
    change π _ _ n (boundary ℤ ℤ _ n u) = 0
    rw [proj_d,hu]
    exact hx
  refine ⟨⟨u,cu⟩,(cls_eq _ _).mpr ⟨w,?_⟩⟩
  dsimp only [send]
  rw [proj_push hj,hu]
  exact hw

open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec TubeSpec.Conclusion
open P202.Cellular KTheoryFoundations.RelativeObstructionStages
open Set

private lemma retractCycle {M : Type} [TopologicalSpace M] [CWStructure M]
    (V : Subcomplex M) (L : Set V) (A Z : Set M)
    (hL : L = (inclusion V) ⁻¹' A) (hiV : MapsTo (inclusion V) L A)
    (cl : closure Z ⊆ interior A) {n : ℕ} (c : Cy A (n+1))
    (H : C(Time × ↥(Zᶜ),M)) (h0 : ∀ x, H (0,x) = x.val)
    (h1 : ∀ x, H (1,x) ∈ V.carrier)
    (stay : ∀ t x, x.val ∈ A → H (t,x) ∈ A) :
    ∃ x : Cy L (n+1), PDSpec.cls c = PDSpec.cls (send hiV x) := by
  let W := ↥((Z)ᶜ)
  let i : C(W,M) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨u,eu⟩ := excise A (Z) cl c
  let r : C(W,V) := ⟨fun x => ⟨H (1,x),h1 x⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hr : MapsTo r (i ⁻¹' A) L := by
    rw [hL]
    exact fun x hx => stay 1 x hx
  let K : i.Homotopy ((inclusion V).comp r) := ⟨H,h0,fun _ => rfl⟩
  have e : send (f := (inclusion V).comp r) (hiV.comp hr) u = send hiV (send hr u) :=
    Subtype.ext (abs_comp r (inclusion V) _ u.val)
  refine ⟨send hr u,eu.trans ?_⟩
  have hiW : MapsTo i (i ⁻¹' A) A := fun _ h => h
  have step := send_homotopy hiW (show MapsTo ((inclusion V).comp r) (i ⁻¹' A) A from hiV.comp hr) K stay u
  exact step.symm.trans (congrArg PDSpec.cls e)

private lemma restrictCycle {M : Manifold} [CWStructure M] {m k n : ℕ}
    (a : Fin m → Tube M (k+1) (k+1)) (dim : M.dim = k+(k+1))
    (hi : Function.Injective (fun z : Fin m × Face (k+1) (k+1) => attach (a z.1) z.2))
    (U S V : Subcomplex M) (hu : U.carrier = unionTubes a)
    (hs : S.carrier = seam a) (hv : V.carrier = exterior a)
    (L : Set V) (hl : L = (inclusion V) ⁻¹' (S.carrier ∪ bd M))
    (c : Cy (U.carrier ∪ bd M) (n+1)) :
    ∃ (hiV : MapsTo (inclusion V) L (U.carrier ∪ bd M)) (x : Cy L (n+1)),
      PDSpec.cls c = PDSpec.cls (send hiV x) := by
  have hd : 1 ≤ k+(k+1) := by omega
  obtain ⟨_,_,_,se,_,hb,_,_⟩ := Tubes.pieces a dim hd hi
  obtain ⟨he,H,h0,h1,_,hfix,hstay⟩ := Tubes.radialRetraction a dim hd hi
  let A := U.carrier ∪ bd M
  have hL : L = (inclusion V) ⁻¹' A := by
    rw [hl,hs,← se]
    ext x
    have hx : inclusion V x ∈ exterior a := hv ▸ x.property
    simp only [mem_preimage,mem_union,mem_inter_iff,hx,and_true,A,hu]
  have hiV : MapsTo (inclusion V) L A := by rw [hL]; exact fun _ h => h
  let j : C(Fin m × Face (k+1) (k+1),M) := ⟨fun z => attach (a z.1) z.2,
    continuous_prod_of_discrete_left.mpr fun i => (a i).embedded.continuous⟩
  have hc : IsClosed (centres a) := by
    exact
      (isCompact_range (j.continuous.comp (continuous_fst.prodMk
      (continuous_snd.prodMk (continuous_const (y := CoreSpec.center (k+1))))))).isClosed
  have cl : closure (centres a) ⊆ interior A := by
    rw [hc.closure_eq]
    apply Subset.trans _ (interior_mono (show unionTubes a ⊆ A by
      rw [← hu]; exact subset_union_left))
    intro x hx
    by_contra h
    exact he (show x ∈ exterior a by rw [exterior,closure_compl]; exact h) hx
  refine ⟨hiV,retractCycle V L A (centres a) hL hiV cl c H h0 ?_ ?_⟩
  · rw [hv]
    exact h1
  intro t x hx
  rcases (show x.val ∈ U.carrier ∪ bd M from hx) with h|h
  · rw [hu] at h
    obtain ⟨⟨l,p⟩,e⟩ := h
    obtain ⟨q,hq⟩ := hstay t x l p e.symm
    left
    rw [hu]
    exact ⟨⟨l,q⟩,hq.symm⟩
  · rw [hfix t x (hb h)]
    exact Or.inr h

theorem projected : CutExteriorClassSpec.projected := by
  intro Y ty cy conn fin X ξ k m hk hm A Q z dis sk P a v iv hq hi g h hg deg
    J ht hb T
  letI := T.cw
  intro finiteM U S V hu hs hv
  letI := subcomplexCWStructure V
  intro L N hl hn n
  obtain ⟨gb,c,y,ec,ey,eg⟩ := deg
  have idM : MapsTo (ContinuousMap.id P.M) (bd P.M) (U.carrier ∪ bd P.M) :=
    fun _ hx => Or.inr hx
  have idY : MapsTo (ContinuousMap.id Y) A.carrier N.carrier := by
    rw [hn]
    exact fun _ hx => Or.inr hx
  have dim : P.M.dim = k+(k+1) := by rw [P.dim]; omega
  rw [T.carrier] at hl
  obtain ⟨inc,x,ex⟩ := restrictCycle a dim hi U S V hu hs hv L.carrier hl (send idM c)
  have track (t : Time) (p : P.M) (hp : p ∈ U.carrier ∪ bd P.M) :
      J (t,p) ∈ N.carrier := by
    rw [hn,hq]
    rcases hp with u|b
    · rw [hu] at u
      obtain ⟨⟨i,w⟩,rfl⟩ := u
      exact Or.inl ⟨i,((ht t i w).trans (hg i w)).symm⟩
    · exact Or.inr (hb t p b)
  have gm : MapsTo g (U.carrier ∪ bd P.M) N.carrier := by
    intro p hp
    simpa using track 0 p hp
  have hm' : MapsTo h (U.carrier ∪ bd P.M) N.carrier := by
    intro p hp
    simpa using track 1 p hp
  refine ⟨x,y,ey,⟨c,send idM c,send inc x,ec,abs_id _ _,rfl,ex⟩,
    send (f := h.comp (inclusion V)) (hm'.comp inc) x,send idY y,rfl,abs_id _ _,?_⟩
  refine (send_homotopy (f := g.comp (inclusion V)) (g := h.comp (inclusion V)) (gm.comp inc) (hm'.comp inc) (J.compContinuousMap (inclusion V))
    (fun t p hp => track t _ (inc hp)) x).trans ?_
  have e₁ : send (f := g.comp (inclusion V)) (gm.comp inc) x = send gm (send inc x) :=
    Subtype.ext (abs_comp (inclusion V) g _ x.val)
  have e₂ : send gm (send idM c) = send idY y := by
    apply Subtype.ext
    change absPush g _ (absPush (ContinuousMap.id P.M) _ c.val) =
      absPush (ContinuousMap.id Y) _ y.val
    rw [abs_id,abs_id]
    exact eg
  rw [e₁,← send_eq gm ex,e₂]

end IndexGeometry.TOP08.CutExteriorClass
