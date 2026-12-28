import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLayer
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreCoBasis
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.LocalSingularComplexes
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellularCover
noncomputable section
open CategoryTheory P202.Cellular P202Specs.Topology SubgroupCover
open P202Specs.SingularChains (Chains)
open P202Specs.SpheresDisks (disk)
open P202Specs.RelativeSingularChains P202Specs.CellularChains
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
open Top03Specs.LocalSystem (transport fiber)
open JointTopology.LocalSystems (integral)
namespace JointTopology.Homotopy.HSerreCoBasis
open HCover.Spec HCellularCover
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X : Type u} [TopologicalSpace X] [CWStructure X] {A : Subcomplex X}
  {x : X} [CWStructure (Total x)] (η : Generators) (D : Lifted A x)

omit [CWStructure X] [CWStructure (Total x)] in
lemma pathOver_mk (q : Total x) {y : X} (e : π x q = y) :
    mkClass ⊥ (pathOver q e) = q := by
  subst y
  exact Sigma.ext rfl (heq_of_eq (Quotient.out_eq q.2))

theorem centers : Expected.centers.{u} := by
  intro X _ _ A x _ D n i
  let c := fun g => liftedCenter D n (D.label n (i,g))
  have hc (g) : mkClass ⊥ (centerPath D n i g) = c g := pathOver_mk _ _
  have tr (g h) : prepend g (c h) = c (g*h) := by
    unfold c liftedCenter center
    rw [← D.deck, D.act.transport, D.translate]
  refine ⟨hc, fun g h => HCover.class_injective ?_, ?_⟩
  · rw [← HCover.prependClass, hc, hc, tr]
  intro q hq
  obtain ⟨g,hg,hu⟩ := HCover.simplyTransitive (c 1) q
    ((D.projects n i 1 (HLayer.origin n)).trans hq.symm)
  rw [tr, mul_one] at hg
  refine ⟨D.label n (i,g), ⟨by rw [Equiv.symm_apply_apply], hg⟩, ?_⟩
  intro j
  obtain ⟨⟨k,h⟩,rfl⟩ := (D.label n).surjective j
  simp only [Equiv.symm_apply_apply]
  rintro ⟨rfl,he⟩
  rw [hu h (by dsimp only; rw [tr, mul_one]; exact he)]

theorem coordinates : Expected.coordinates.{u,v} := by
  intro X _ _ A x _ η D B hA L n
  have out (c : Cell X n) : c ∉ A.cells n := by
    intro hc
    have hm : interiorMap X n c ⟨0,by simp⟩ ∈ A.carrier :=
      Set.mem_iUnion₂.mpr ⟨n,⟨c,hc⟩,_,rfl⟩
    rw [hA] at hm
    exact hm
  let idx (c : Cell X n) : Index A n := ⟨c,out c⟩
  refine ⟨⟨⟨Subtype.val,idx,fun _ => rfl,fun _ => rfl⟩,fun _ => rfl⟩,?_⟩
  let T := fun i g => transport L (centerPath D n i g)
  have mul (i g h) : T i (g*h) = (transport L (pathClass g)).trans (T i h) := by
    unfold T
    rw [(centers D n i).2.1]
    exact Top03.LocalSystem.transport_trans L _ _
  let F : ↥(C3_7.equivariant D L n) →+ Values L n :=
    { toFun := fun f c => T (idx c) 1 (f.val (B.b n (D.label n (idx c,1))))
      map_zero' := by ext c; exact map_zero _
      map_add' := by intro f k; funext c; exact map_add _ _ _ }
  have evalF (f : C3_7.equivariant D L n) (i : Index A n) (g) :
      F f i.val = T i g (f.val (B.b n (D.label n (i,g)))) := by
    have he := f.property g (B.b n (D.label n (i,1)))
    rw [B.equiv, mul_one] at he
    rw [he, show T i g = _ from (congrArg (T i) (mul_one g).symm).trans (mul i g 1)]
    exact (congrArg (T i 1) ((transport L (pathClass g)).apply_symm_apply _)).symm
  let coeff (z : Values L n) (a : Index A n × Pi1 X x) : fiber L x := (T a.1 a.2).symm (z a.1.val)
  let G (z : Values L n) := (B.b n).constr ℕ fun j => coeff z ((D.label n).symm j)
  have evalG (z : Values L n) (i : Index A n) (g) :
      G z (B.b n (D.label n (i,g))) = (T i g).symm (z i.val) := by
    simp only [G, Module.Basis.constr_basis, Equiv.symm_apply_apply]
    rfl
  have mem (z : Values L n) : G z ∈ C3_7.equivariant D L n := by
    intro g
    suffices (G z).comp (leftC D.act g n).hom =
        (transport L (pathClass g)).symm.toLinearMap.comp (G z) from DFunLike.congr_fun this
    apply (B.b n).ext
    intro j
    obtain ⟨⟨i,h⟩,rfl⟩ := (D.label n).surjective j
    change G z (leftC D.act g n (B.b n (D.label n (i,h)))) = _
    rw [B.equiv, evalG, mul, LinearMap.comp_apply, evalG]
    rfl
  let e : ↥(C3_7.equivariant D L n) ≃+ Values L n :=
    { toFun := F
      invFun := fun z => ⟨G z,mem z⟩
      map_add' := F.map_add
      left_inv := by
        intro f
        apply Subtype.ext
        apply (B.b n).ext
        intro j
        obtain ⟨⟨i,g⟩,rfl⟩ := (D.label n).surjective j
        exact (evalG (F f) i g).trans (by rw [evalF, LinearEquiv.symm_apply_apply])
      right_inv := by
        intro z
        funext c
        change T (idx c) 1 (G z (B.b n (D.label n (idx c,1)))) = z c
        rw [evalG, LinearEquiv.apply_symm_apply]
        }
  exact ⟨e,evalF,evalG⟩

private theorem descend {U : Type u} {V : Type v} {W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℤ U] [Module ℤ V] [Module ℤ W]
    (f : U →ₗ[ℤ] V) (g : U →ₗ[ℤ] W)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a, f a = 0 ↔ g a = 0) :
    ∃ e : V ≃ₗ[ℤ] W, ∀ a, e (f a) = g a := by
  let l := LinearMap.liftOfSurjective hf ⟨g,fun a ha => (h a).mp ha⟩
  have hl (a) : l (f a) = g a := LinearMap.equivOfSurjective_apply _ _
  have bij : Function.Bijective l := by
    constructor
    · apply (injective_iff_map_eq_zero l).2
      intro b
      obtain ⟨a,rfl⟩ := hf b
      rw [hl]
      exact (h a).mpr
    · intro c
      obtain ⟨a,rfl⟩ := hg c
      exact ⟨_,hl a⟩
  exact ⟨LinearEquiv.ofBijective l bij,hl⟩

open CategoryTheory.ShortComplex
private theorem transfer (S : ShortComplex (ModuleCat.{0} ℤ))
    (T : ShortComplex (ModuleCat.{u} ℤ))
    (a : S.X₁ ≃ₗ[ℤ] T.X₁) (b : S.X₂ ≃ₗ[ℤ] T.X₂)
    (ha : ∀ z, b (S.f z) = T.f (a z))
    (hb : ∀ z, S.g z = 0 ↔ T.g (b z) = 0) :
    ∃ e : S.homology ≃ₗ[ℤ] T.homology, ∀ x : S.cycles, ∃ y : T.cycles,
      T.iCycles y = b (S.iCycles x) ∧ T.homologyπ y = e (S.homologyπ x) := by
  let k : S.moduleCatLeftHomologyData.K ≃ₗ[ℤ] T.moduleCatLeftHomologyData.K :=
    { toFun := fun z => ⟨b z.val,(hb _).mp z.property⟩
      invFun := fun z => ⟨b.symm z.val,(hb _).mpr (by rw [LinearEquiv.apply_symm_apply]; exact z.property)⟩
      left_inv := fun z => Subtype.ext (b.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (b.apply_symm_apply z.val)
      map_add' := fun z w => Subtype.ext (map_add b z.val w.val)
      map_smul' := fun r z => Subtype.ext (b.map_smul r z.val) }
  let c := S.moduleCatCyclesIso.toLinearEquiv.trans
    (k.trans T.moduleCatCyclesIso.toLinearEquiv.symm)
  have hc (z) : T.iCycles (c z) = b (S.iCycles z) := by
    have hs : (S.moduleCatCyclesIso.hom z).val = S.iCycles z :=
      congrArg (fun f : S.cycles ⟶ S.X₂ => f z) S.moduleCatCyclesIso_hom_i
    rw [← hs]
    exact congrArg (fun f => f (k (S.moduleCatCyclesIso.hom z))) T.moduleCatCyclesIso_inv_iCycles
  have h (z) : S.homologyπ z = 0 ↔ T.homologyπ (c z) = 0 := by
    rw [P202.CupProduct.shortComplex_homologyπ_eq_zero_iff,
      P202.CupProduct.shortComplex_homologyπ_eq_zero_iff, hc]
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨a w, (ha w).symm.trans (congrArg b hw)⟩
    · rintro ⟨w,hw⟩
      obtain ⟨v,rfl⟩ := a.surjective w
      exact ⟨v,b.injective ((ha v).trans hw)⟩
  obtain ⟨e,he⟩ := descend S.homologyπ.hom (T.homologyπ.hom.comp c.toLinearMap)
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    (((ModuleCat.epi_iff_surjective T.homologyπ).mp inferInstance).comp c.surjective) h
  exact ⟨e, fun x => ⟨c x,hc x,(he x).symm⟩⟩

open HLayer P202Specs.SpheresDisks P202Specs.SingularChains HomologicalComplex
set_option backward.defeqAttrib.useBackward true

private theorem degrees (p n : ℕ) :
    ∃ b : (relC (diskPair p)).X (n : ℤ) ≃ₗ[ℤ] (relC (raisedPair.{u} p)).X (n : ℤ),
      ∀ v, b (toDisk p n v) = projectChain (raisedPair p) v := by
  let P := raisedPair.{u} p
  let r := (projection NZ P).f n
  let t := (ordinaryDegreeIso ℤ ℤ P n).inv
  have ker : ((inclusion NZ P).f n).hom.range = r.hom.ker :=
    ((ShortComplex.cokernelSequence_exact (inclusion NZ P)).map
      (HomologicalComplex.eval (ModuleCat ℤ) _ n)).moduleCat_range_eq_ker
  have eq : r ≫ t = (ordinaryNonnegativeIso ℤ ℤ P.space n).inv ≫
      (projection (ordinaryFunctor ℤ ℤ) P).f n := by
    apply (cancel_mono (ordinaryDegreeIso ℤ ℤ P n).hom).mp
    dsimp only [r,t]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
      P202.RelativeSingularChains.ordinary_degree, Iso.inv_hom_id_assoc]
  obtain ⟨b,hb⟩ := descend (toDisk.{u} p n) (r ≫ t).hom (toDisk_surj p n)
    ((ModuleCat.epi_iff_surjective (r ≫ t)).mp inferInstance) (by
      intro v
      rw [← LinearMap.mem_ker, toDisk_ker, ker, LinearMap.mem_ker]
      exact (map_eq_zero_iff t.hom ((ModuleCat.mono_iff_injective t).mp inferInstance)).symm)
  refine ⟨b, fun v => (hb v).trans ?_⟩
  rw [eq]
  rfl

private theorem orient (p : ℕ) (z : Chains ℤ (disk p) p) (hz : Fundamental p z) :
    ∃ o : Orientation.{u} p, Incidence.Splitting.Represents (referenceDiskPair p) p
      (insertChain (raiseChain p z)) (o 1) := by
  let S := relC (diskPair p)
  let P := raisedPair.{u} p
  let T := relC P
  choose b hb using degrees.{u} p
  have comm (n : ℕ) (w : S.X ((n+1 : ℕ) : ℤ)) :
      b n (S.d ((n+1 : ℕ) : ℤ) n w) = T.d ((n+1 : ℕ) : ℤ) n (b (n+1) w) := by
    obtain ⟨v,rfl⟩ := toDisk_surj.{u} p (n+1) w
    dsimp only [S,T,P]
    rw [toDisk_boundary, hb, hb]
    unfold projectChain
    rw [← ModuleCat.comp_apply, Hom.comm, ModuleCat.comp_apply]
    exact congrArg ((projection (ordinaryFunctor ℤ ℤ) P).f n) (DiskQuotient.insert_d (bigDisk p) n v).symm
  have prev (j : ℤ) (hj : j = ((p+1 : ℕ) : ℤ)) :
      ∃ a : S.X j ≃ₗ[ℤ] T.X j, ∀ w, b p (S.d j p w) = T.d j p (a w) := by
    subst j
    exact ⟨b _,comm p⟩
  obtain ⟨a,ha⟩ := prev ((ComplexShape.down ℤ).prev p)
    ((ComplexShape.down ℤ).prev_eq' (by simp))
  have next (n : ℕ) (w : S.X (n : ℤ)) :
      S.d n ((ComplexShape.down ℤ).next n) w = 0 ↔
      T.d n ((ComplexShape.down ℤ).next n) (b n w) = 0 := by
    cases n with
    | zero =>
      rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel (0 : ℕ) (-1) by decide)]
      exact iff_of_true
        ((ModuleCat.subsingleton_of_isZero
          (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (diskPair p) (-1) (by decide)).1).elim _ _)
        ((ModuleCat.subsingleton_of_isZero
          (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P (-1) (by decide)).1).elim _ _)
    | succ n =>
      rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel
        ((n+1 : ℕ) : ℤ) (n : ℤ) by simp)]
      rw [← comm, map_eq_zero_iff _ (b n).injective]
  obtain ⟨e,he⟩ := transfer (S.sc p) (T.sc p) a (b p) ha (next p)
  obtain ⟨x,hx,l,hl⟩ := hz
  obtain ⟨y,hy,ey⟩ := he x
  refine ⟨l.symm.trans e,y,?_,?_⟩
  · change T.iCycles _ y = projectChain P (raiseChain p z)
    change S.iCycles _ x = projectChain (diskPair p) z at hx
    change T.iCycles _ y = b p (S.iCycles _ x) at hy
    rw [hy,hx,← toDisk_top.{u},hb]
  · exact ey.trans (congrArg e (l.symm_apply_eq.mpr hl.symm).symm)

theorem basis : Expected.basis.{u} := by
  intro X _ _ A x _ η D h
  choose o ho using fun n => orient.{u} n (η n) (h n)
  obtain ⟨b,hb,ht,_⟩ := (HCellularCover.comparison D).2.2.2 o
  exact ⟨⟨o,ho,b,hb,ht⟩⟩

end JointTopology.Homotopy.HSerreCoBasis
