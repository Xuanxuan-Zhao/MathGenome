import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellularCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSingLocalCover
noncomputable section
open CategoryTheory P202.Cellular P202Specs.Topology
open P202Specs.RelativeSingularChains (relativeHomologyFunctor projection)
open P202Specs.SingularChains (chainFunctor)
open Top03Specs.LocalSystem (transport fiber)
open JointTopology.LocalSystems hiding transport
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
open Classical
open scoped TensorProduct DirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace JointTopology.Homotopy.C3_7
open HCover.Spec HCellularCover
universe u v w
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {A : Subcomplex X} {B : Subcomplex Y}
  {x : X} {y : Y} [CWStructure (Total x)] [CWStructure (Total y)]
  (D : Lifted A x) (L : integral.{v,u} X)

lemma balance_eq (n : ℕ) (g : Pi1 X x) (m : fiber L x) (c : C D n) :
    pureCell D L n m (leftC D.act g n c) =
    pureCell D L n (transport L (pathClass g) m) c := by
  apply sub_eq_zero.mp
  unfold pureCell
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span ⟨g,m,c,rfl⟩)

lemma expand {I V W : Type*} [AddCommGroup V] [Module ℤ V] [AddCommGroup W]
    (b : Module.Basis I ℤ V) (d : V) (f : V →+ W)
    (h : I → W) (hf : ∀ i, f (b i) = h i) :
    f d = (b.repr d).sum fun i k => k • h i := by
  conv_lhs => rw [← b.linearCombination_repr d, Finsupp.linearCombination_apply]
  rw [map_finsuppSum]
  apply Finsupp.sum_congr
  intro i hi
  refine (congrArg f (int_smul_eq_zsmul (inferInstance : Module ℤ V) (b.repr d i) (b i))).trans ?_
  rw [map_zsmul, hf]

theorem prove_incidence : incidence.{u,v} := by
  intro X _ _ A x _ D L o
  obtain ⟨b,hb,ht,_⟩ := (HCellularCover.comparison D).2.2.2 o
  refine ⟨b,hb,?_⟩
  intro n c
  dsimp only
  constructor
  · intro f
    apply expand _ _ f.val.toAddMonoidHom
    intro i
    obtain ⟨⟨j,g⟩,rfl⟩ := (D.label n).surjective i
    simp only [Equiv.symm_apply_apply]
    simpa only [ht, mul_one] using! f.property g (b n (D.label n (j,1)))
  · intro m
    let F : C D n →+ T D L n :=
      (balance D L n).mkQ.toAddMonoidHom.comp (TensorProduct.mk ℤ (fiber L x) (C D n) m).toAddMonoidHom
    apply expand (b n) (CellChains.boundary D.sub ℤ ℤ n (b (n+1) c)) F
    intro i
    obtain ⟨⟨j,g⟩,rfl⟩ := (D.label n).surjective i
    simp only [Equiv.symm_apply_apply]
    simpa only [ht, mul_one] using! balance_eq D L n g m (b n (D.label n (j,1)))

theorem prove_components : components.{u,v,w} := by
  intro ι X _ _ A x _ D L W n
  exact ⟨(Compare.families (fun i => ((W i).tensor.toHomologyIso n).toLinearEquiv.toAddEquiv)).2,
    (Compare.families (fun i => ((W i).hom.toHomologyIso n).toLinearEquiv.toAddEquiv)).1⟩


section Functors
open Opposite HomologicalComplex
variable (x : X)
abbrev RSpace := Rep.{u} ℤ (Pi1 X x)

def eqMaps (V : RSpace x) : Submodule ℤ (V →ₗ[ℤ] fiber L x) where
  carrier := {f | ∀ g c, f (V.ρ g c) = (transport L (pathClass g)).symm (f c)}
  zero_mem' := fun _ _ => (map_zero _).symm
  add_mem' := by
    intro f k hf hk g c
    simp only [LinearMap.add_apply, hf g c, hk g c, map_add]
  smul_mem' := by
    intro r f hf g c
    change r • f (V.ρ g c) = (transport L (pathClass g)).symm (r • f c)
    rw [hf g c, map_zsmul]

def dualFunctor : (RSpace x)ᵒᵖ ⥤ ModuleCat.{max u v} ℤ where
  obj V := ModuleCat.of ℤ ↥(eqMaps L x V.unop)
  map {V W} f := ModuleCat.ofHom {
    toFun z := ⟨z.val.comp f.unop.hom.toLinearMap, by
      intro g c
      change z.val (f.unop.hom (W.unop.ρ g c)) = _
      rw [Rep.hom_comm_apply]
      exact z.property g _⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (dualFunctor L x).Additive where
  map_add := by
    intro V W f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    apply LinearMap.ext
    intro c
    exact z.val.map_add (f.unop.hom c) (g.unop.hom c)

def rel (V : RSpace x) : Submodule ℤ (fiber L x ⊗[ℤ] V) :=
  Submodule.span ℤ {z | ∃ (g : Pi1 X x) (m : fiber L x) (c : V),
    m ⊗ₜ[ℤ] (V.ρ g c) - (transport L (pathClass g) m) ⊗ₜ[ℤ] c = z}

abbrev balanced (V : RSpace x) := (fiber L x ⊗[ℤ] V) ⧸ rel L x V

def tensorMap {V W : RSpace x} (f : V ⟶ W) :
    balanced L x V →ₗ[ℤ] balanced L x W :=
  (rel L x V).mapQ (rel L x W) (f.hom.toLinearMap.lTensor (fiber L x)) (by
    apply Submodule.span_le.mpr
    rintro z ⟨g,m,c,rfl⟩
    apply Submodule.mem_comap.mpr
    rw [map_sub]
    change m ⊗ₜ[ℤ] f.hom (V.ρ g c) - (transport L (pathClass g) m) ⊗ₜ[ℤ] f.hom c ∈ rel L x W
    rw [Rep.hom_comm_apply]
    exact Submodule.subset_span ⟨g,m,f.hom c,rfl⟩)

lemma tensor_ext {V W : RSpace x} {f g : balanced L x V →ₗ[ℤ] balanced L x W}
    (h : ∀ m c, f ((rel L x V).mkQ (m ⊗ₜ[ℤ] c)) = g ((rel L x V).mkQ (m ⊗ₜ[ℤ] c))) :
    f = g := by
  apply LinearMap.ext
  intro z
  obtain ⟨z,rfl⟩ := (rel L x V).mkQ_surjective z
  induction z using TensorProduct.inductionOn with
  | tmul m c => exact h m c
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

def tensorFunctor : RSpace x ⥤ ModuleCat.{max u v} ℤ where
  obj V := ModuleCat.of ℤ (balanced L x V)
  map f := ModuleCat.ofHom (tensorMap L x f)
  map_id V := ModuleCat.hom_ext (tensor_ext L x (V := V) (W := V) (fun _ _ => rfl))
  map_comp {V _W Z} _f _g := ModuleCat.hom_ext (tensor_ext L x (V := V) (W := Z) (fun _ _ => rfl))

instance : (tensorFunctor L x).Additive where
  map_add := by
    intro V W f g
    apply ModuleCat.hom_ext
    apply tensor_ext L x (V := V) (W := W)
    intro m c
    change (rel L x W).mkQ (m ⊗ₜ[ℤ] (f.hom c + g.hom c)) =
      (rel L x W).mkQ (m ⊗ₜ[ℤ] f.hom c) + (rel L x W).mkQ (m ⊗ₜ[ℤ] g.hom c)
    rw [TensorProduct.tmul_add, map_add]

end Functors
open HomologicalComplex CategoryTheory.Limits

abbrev cellularRep := (cellularAction D.act).chains
abbrev singularRep := (singularAction D.act).chains

lemma liftComparison :
    ∃ (p : Comparison D.act) (e : HomotopyEquiv (cellularRep D) (singularRep D)),
      ∀ n c, (e.hom.f n).hom c = p.e.hom.f n c := by
  obtain ⟨p⟩ := (HCellularCover.comparison D).1
  let r := cellularAction D.act
  let s := singularAction D.act
  have : ∀ n, Projective (r.chains.X n) := projectiveCell D.act
  have : ∀ n, Projective (s.chains.X n) := projectiveSing D.act
  obtain ⟨e,he⟩ := (ChainComplex.quasiIso_iff_of_projective _).mp
    (r.liftQuasi s p.e.hom p.forward (by infer_instance))
  refine ⟨p,e,?_⟩
  rw [he]
  exact fun _ _ => rfl

def oppositeEquiv {V : Type*} [Category* V] [Preadditive V]
    {K M : ChainComplex V ℕ} (e : HomotopyEquiv K M) :
    HomotopyEquiv M.op K.op where
  hom := (opFunctor _ (.down ℕ)).map e.hom.op
  inv := (opFunctor _ (.down ℕ)).map e.inv.op
  homotopyHomInvId := e.homotopyInvHomId.op
  homotopyInvHomId := e.homotopyHomInvId.op

open Top03Specs.UniversalCoverChainModel (Models)
abbrev singT := ((tensorFunctor L x).mapHomologicalComplex _).obj (singularRep D)
abbrev singH := ((dualFunctor L x).mapHomologicalComplex _).obj (singularRep D).op

structure SingularCoordinates (M : Models.{u,v} x)
    (R : HSingLocalCover.Relative (P := total A) M L) where
  s : ∀ n, (singT D L).X n ≃ₗ[ℤ] RelativeChain (total A) L n
  z : ∀ n, (singH D L).X n ≃ₗ[ℤ] RelativeCochain (total A) L n
  ds : ∀ n c, s n ((singT D L).d (n+1) n c) = relativeBoundary (total A) L n (s (n+1) c)
  dz : ∀ n f, z (n+1) ((singH D L).d n (n+1) f) = relativeCoboundary (total A) L n (z n f)
  eval : ∀ n (f : eqMaps L x ((singularRep D).X n)) a,
    f.val (proj D n a) = (R.cochains n (z n f)).val a
  send : ∀ n m a, s n ((rel L x ((singularRep D).X n)).mkQ
      (m ⊗ₜ[ℤ] (show ((singularRep D).X n) from proj D n a))) =
      R.chains n (HSingLocalCover.dotTensor (P := total A) M L m a)

lemma modelOfCoordinates (M : Models.{u,v} x) (R : HSingLocalCover.Relative (P := total A) M L)
    (S : SingularCoordinates D L M R) : Nonempty (Model D L) := by
  obtain ⟨p,e,he⟩ := liftComparison D
  refine ⟨{
    p := p
    M := M
    R := R
    cell := ((tensorFunctor L x).mapHomologicalComplex _).obj (cellularRep D)
    dual := ((dualFunctor L x).mapHomologicalComplex _).obj (cellularRep D).op
    sing := singT D L
    co := singH D L
    t := fun n => LinearEquiv.refl ℤ (T D L n)
    h := fun n => LinearEquiv.refl ℤ ↥(equivariant D L n)
    s := S.s
    z := S.z
    dt := ?_
    dh := ?_
    ds := S.ds
    dz := S.dz
    tensor := (tensorFunctor L x).mapHomotopyEquiv e
    hom := (dualFunctor L x).mapHomotopyEquiv (oppositeEquiv e)
    eval := ?_
    pushPure := ?_ }⟩
  · intro n m c
    change (balance D L n).mkQ (m ⊗ₜ[ℤ] ((CCell D.sub).d (n+1) n c)) = _
    rw [show (CCell D.sub).d (n+1) n = CellChains.boundary D.sub ℤ ℤ n from
      ChainComplex.of_d _ _ n]
    rfl
  · intro n f c
    change f.val ((CCell D.sub).d (n+1) n c) = _
    rw [show (CCell D.sub).d (n+1) n = CellChains.boundary D.sub ℤ ℤ n from
      ChainComplex.of_d _ _ n]
    rfl
  · intro n f c a ha
    change f.val ((e.hom.f n).hom c) = _
    rw [he,ha]
    exact S.eval n f a
  · intro n m c a ha
    change S.s n ((rel L x ((singularRep D).X n)).mkQ (m ⊗ₜ[ℤ] (e.hom.f n).hom c)) = _
    rw [he,ha]
    exact S.send n m a


open Top03.UniversalCoverDeckAction
open P202Specs.RelativeSingularChains (InSubspace Outside projection_map)
open P202Specs.SingularChains (Simplex simplexEquiv)
open HSingLocalCover (Lift)
variable (M : Models.{u,v} x)

lemma proj_surj (n : ℕ) : Function.Surjective (proj D n).hom := by
  obtain ⟨e,h⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ (total D.sub) n
  intro c
  obtain ⟨a,ha⟩ := P202.RelativeSingularChains.outsideProjection_surjective ℤ ℤ (total D.sub) n (e c)
  exact ⟨a,e.injective ((h a).trans ha)⟩

include L in
lemma proj_deck (g : Pi1 X x) (n : ℕ) (a : CoverChains x n) :
    proj D n (rightChain M.continuousDeck n g.unop a) =
      ((singularRep D).X n).ρ g (proj D n a) := by
  let f := onTotal D.sub D.sub (D.act.act g) (D.act.stable g)
  have hf : TopCat.ofHom (deckMap M.continuousDeck g.unop) = f.map := by
    ext z
    exact ((HSingLocalCover.action (total A) x M L g).1 z).trans (D.deck g z).symm
  have eq := congrArg (fun k => HomologicalComplex.Hom.f k n)
    (projection_map (chainFunctor ℤ ℤ) f)
  change (((chainFunctor ℤ ℤ).map (TopCat.ofHom (deckMap M.continuousDeck g.unop)) |>.f n) ≫
    proj D n) a = _
  rw [hf]
  exact congrArg (fun k => k a) eq.symm

lemma proj_zero (n : ℕ) (s : Simplex (TopCat.of X) n) (hs : inside (total A) s)
    (t : Lift (P := total A) x s) : proj D n (Finsupp.single t.val 1) = 0 := by
  obtain ⟨e,h⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ (total D.sub) n
  apply e.injective
  rw [map_zero]
  refine (h _).trans ?_
  ext i
  change (Finsupp.single t.val (1 : ℤ)) i.val = 0
  apply Finsupp.single_eq_of_ne
  intro hi
  apply i.property
  intro z
  rw [hi]
  change simplexEquiv (CoverCat x) n t.val z ∈ D.sub.carrier
  rw [D.full]
  change endpoint x (simplexEquiv (CoverCat x) n t.val z) ∈ A.carrier
  rw [t.property z]
  exact hs z

lemma proj_ker [ConnectedSpace X] (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℤ V]
    (f : CoverChains x n →ₗ[ℤ] V)
    (hf : ∀ s : Simplex (TopCat.of X) n, inside (total A) s →
      ∀ t : Lift (P := total A) x s, f (Finsupp.single t.val 1) = 0) :
    (proj D n).hom.ker ≤ f.ker := by
  obtain ⟨e,h⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ (total D.sub) n
  intro (c : CoverChains x n) hc
  have hz := (h c).symm.trans ((congrArg e (LinearMap.mem_ker.mp hc)).trans e.map_zero)
  change f c = 0
  change (c : Simplex (CoverCat x) n →₀ ℤ) ∈ f.ker
  rw [← Finsupp.sum_single c]
  apply Submodule.sum_mem
  intro t ht
  have hin : InSubspace (total D.sub) n t := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp ht) (congrArg (fun a => a (⟨t,hn⟩ : Outside (total D.sub) n)) hz)
  let s := (simplexEquiv (TopCat.of X) n).symm
    ((show C(Total x,X) from ⟨π x, (P202.Topology.covering_to_library (HCellCover.deckOrbit x).1).continuous⟩).comp (simplexEquiv (CoverCat x) n t))
  have ht' : Top03.SingularSimplexLifts.IsLift (endpoint x) s t := by
    intro z
    unfold s
    rw [Equiv.apply_symm_apply]
    rfl
  have hs : inside (total A) s := by
    intro z
    have hh : simplexEquiv (CoverCat x) n t z ∈ D.sub.carrier := hin z
    rw [D.full] at hh
    change simplexEquiv (TopCat.of X) n s z ∈ A.carrier
    rw [← ht' z]
    exact hh
  have hh : f (Finsupp.single t 1) = 0 := hf s hs ⟨t,ht'⟩
  change f (Finsupp.single t (c t)) = 0
  simpa only [Finsupp.smul_single_one, smul_eq_mul, mul_one, smul_zero] using
    (f.map_smul (c t) (Finsupp.single t 1)).trans (by rw [hh, smul_zero])

open Top03Specs.UniversalCoverChainModel (V homTerm)
open private groupRing_ext from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.UniversalCoverChainModel

abbrev Hs (n : ℕ) := eqMaps L x ((singularRep D).X n)

def upHom (n : ℕ) (f : Hs D L n) :
    HSingLocalCover.annihilator (P := total A) M L n := by
  letI := M.actions.leftModule n
  let h : CoverChains x n →+ V x L := f.val.toAddMonoidHom.comp (proj D n).hom.toAddMonoidHom
  refine ⟨{ toAddHom := h, map_smul' := ?_ }, ?_⟩
  · intro r a
    let F : GroupRing x →+ V x L :=
      AddMonoidHom.mk' (fun z => h (z • a)) (by intro i j; rw [add_smul,map_add])
    let G : GroupRing x →+ V x L :=
      AddMonoidHom.mk' (fun z => z • h a) (by intro i j; rw [add_smul])
    refine groupRing_ext F G (fun g => ?_) r
    change f.val (proj D n (M.actions.left n (MonoidAlgebra.of ℤ _ g) a)) =
      (MonoidAlgebra.of ℤ _ g) • h a
    rw [M.actions.left_generator,Top03.LocalMonodromy.evaluate_action]
    let k : Pi1 X x := MulOpposite.op g⁻¹
    refine (congrArg f.val (proj_deck D L M k n a)).trans ((f.property k _).trans ?_)
    rw [← Top03.LocalSystem.transport_symm]
    change transport L ((g⁻¹).toPath.symm) (h a) = _
    rw [show (g⁻¹).toPath.symm = g.toPath from congrArg (fun z : FundamentalGroup X x => z.toPath) (inv_inv g)]
  · intro s hs t
    change f.val (proj D n (Finsupp.single t.val 1)) = 0
    rw [proj_zero D n s hs t,map_zero]

lemma hom_bijective [ConnectedSpace X] (n : ℕ) : Function.Bijective (upHom D L M n) := by
  constructor
  · intro f g h
    apply Subtype.ext
    apply LinearMap.ext
    intro c
    obtain ⟨a,rfl⟩ := proj_surj D n c
    exact congrArg (fun z : HSingLocalCover.annihilator (P := total A) M L n => z.val a) h
  · intro h
    letI := M.actions.leftModule n
    let f : CoverChains x n →ₗ[ℤ] fiber L x :=
      { toAddHom := h.val.toAddHom
        map_smul' := by
          intro k c
          exact (map_zsmul h.val k c).trans (int_smul_eq_zsmul (fiber L x).isModule k (h.val c)).symm }
    have hf := proj_ker D n f (fun s hs t => h.property s hs t)
    let j := (proj D n).hom.liftOfSurjective (proj_surj D n) ⟨f,hf⟩
    have hj (a : CoverChains x n) : j (proj D n a) = h.val a :=
      LinearMap.equivOfSurjective_apply (m := a) (proj_surj D n) hf
    refine ⟨⟨j,?_⟩,?_⟩
    · intro g c
      obtain ⟨a,rfl⟩ := proj_surj D n c
      change j (((singularRep D).X n).ρ g (proj D n a)) = (transport L (pathClass g)).symm (j (proj D n a))
      rw [← proj_deck D L M, hj, hj]
      exact ((HSingLocalCover.action (total A) x M L g).2.2 n a).2 h.val
    · apply Subtype.ext
      apply LinearMap.ext
      exact hj

variable [ConnectedSpace X] (R : HSingLocalCover.Relative (P := total A) M L)
def dualCoordinates (n : ℕ) : (singH D L).X n ≃ₗ[ℤ] RelativeCochain (total A) L n := by
  let e : ↥(Hs D L n) ≃+ ↥(HSingLocalCover.annihilator (P := total A) M L n) :=
    { Equiv.ofBijective _ (hom_bijective D L M n) with map_add' := fun _ _ => rfl }
  exact (e.trans (R.cochains n).symm).toIntLinearEquiv

lemma dual_apply (n : ℕ) (f : Hs D L n) (a : CoverChains x n) :
    (R.cochains n (dualCoordinates D L M R n f)).val a = f.val (proj D n a) := by
  change (R.cochains n ((R.cochains n).symm (upHom D L M n f))).val a = _
  rw [AddEquiv.apply_symm_apply]
  rfl

lemma dual_diff (n : ℕ) (f : Hs D L n) :
    dualCoordinates D L M R (n+1) ((singH D L).d n (n+1) f) =
    relativeCoboundary (total A) L n (dualCoordinates D L M R n f) := by
  apply (R.cochains (n+1)).injective
  apply Subtype.ext
  letI := M.actions.leftModule (n+1)
  apply LinearMap.ext
  intro a
  rw [R.codifferential,dual_apply,dual_apply]
  exact congrArg f.val (congrArg (fun k => k a)
    ((projection (chainFunctor ℤ ℤ) (total D.sub)).comm (n+1) n))

open Top03Specs.UniversalCoverChainModel (tensorTerm)
open HSingLocalCover (dotTensor relations)
namespace BT
def linear {U W : Type*} [AddCommGroup U] [AddCommGroup W] [Module ℤ U] [Module ℤ W]
    (f : U →+ W) : U →ₗ[ℤ] W where
  toAddHom := f
  map_smul' k a := by
    exact (congrArg f (int_smul_eq_zsmul _ k a)).trans
      ((map_zsmul f k a).trans (int_smul_eq_zsmul _ k (f a)).symm)

abbrev Q {A : Subcomplex X} (n : ℕ) := tensorTerm M.actions L n ⧸ relations (P := total A) M L n
abbrev RepTerm (n : ℕ) := (singularRep D).X n
abbrev dot (n : ℕ) (m : fiber L x) (a : CoverChains x n) : (singT D L).X n :=
  (rel L x (RepTerm D n)).mkQ (m ⊗ₜ[ℤ] (show RepTerm D n from proj D n a))

lemma dot_add (n : ℕ) (m : fiber L x) (a b : CoverChains x n) :
    dot D L n m (a+b) = dot D L n m a + dot D L n m b := by
  unfold dot
  rw [map_add,TensorProduct.tmul_add,map_add]

lemma add_dot (n : ℕ) (m m' : fiber L x) (a : CoverChains x n) :
    dot D L n (m+m') a = dot D L n m a + dot D L n m' a := by
  unfold dot
  rw [TensorProduct.add_tmul,map_add]

lemma dot_right (n : ℕ) (m : fiber L x) (a : CoverChains x n) (g : Pi1 X x) :
    dot D L n m (rightChain M.continuousDeck n g.unop a) =
    dot D L n (transport L (pathClass g) m) a := by
  unfold dot
  rw [proj_deck D L M]
  apply sub_eq_zero.mp
  refine (map_sub (rel L x (RepTerm D n)).mkQ _ _).symm.trans ?_
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span ⟨g,m,proj D n a,rfl⟩)

def fromTensor (n : ℕ) : tensorTerm M.actions L n →+ (singT D L).X n := by
  letI := M.actions.rightModule n
  refine P103.BalancedTensor.lift (P103.BalancedTensor.Pairing.ofFun (R := GroupRing x)
    (fun (a : CoverChains x n) (m : V x L) => dot D L n m a)
    (fun _ _ _ => dot_add D L n _ _ _) (fun _ _ _ => add_dot D L n _ _ _) ?_)
  intro r a m
  let f : GroupRing x →+ (singT D L).X n :=
    AddMonoidHom.mk' (fun z => dot D L n m (MulOpposite.op z • a)) (by
      intro i j
      rw [MulOpposite.op_add,add_smul,dot_add])
  let k : GroupRing x →+ (singT D L).X n :=
    AddMonoidHom.mk' (fun z => dot D L n (z • m) a) (by intro i j; rw [add_smul,add_dot])
  refine groupRing_ext f k (fun g => ?_) r
  change dot D L n m (M.actions.right n (MulOpposite.op (MonoidAlgebra.of ℤ _ g)) a) =
    dot D L n ((MonoidAlgebra.of ℤ _ g) • m) a
  rw [M.actions.right_generator,Top03.LocalMonodromy.evaluate_action]
  exact dot_right D L M n m a (MulOpposite.op g)

def fromQ (n : ℕ) : Q (A := A) L M n →ₗ[ℤ] (singT D L).X n :=
  (relations (P := total A) M L n).liftQ (linear (fromTensor D L M n)) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,t,m,rfl⟩
    change dot D L n m (Finsupp.single t.val 1) = 0
    unfold dot
    rw [proj_zero D n s hs t,TensorProduct.tmul_zero,map_zero])



def paired (n : ℕ) (m : fiber L x) : CoverChains x n →ₗ[ℤ] Q (A := A) L M n := by
  letI := M.actions.rightModule n
  exact linear ((relations (P := total A) M L n).mkQ.toAddMonoidHom.comp
    ((P103.BalancedTensor.pairing (R := GroupRing x) (A := CoverChains x n)
      (B := ↥(V x L))).toBiadditive.flip m))

def descend (n : ℕ) (m : fiber L x) : RepTerm D n →ₗ[ℤ] Q (A := A) L M n :=
  (proj D n).hom.liftOfSurjective (proj_surj D n) ⟨paired (A := A) L M n m,
    proj_ker D n _ (by
      intro s hs t
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨s,hs,t,m,rfl⟩))⟩

lemma descend_proj (n : ℕ) (m : fiber L x) (a : CoverChains x n) :
    descend D L M n m (proj D n a) = dotTensor (P := total A) M L m a := by
  unfold descend
  exact LinearMap.equivOfSurjective_apply (m := a) (proj_surj D n) _

def pairing (n : ℕ) : fiber L x →ₗ[ℤ] RepTerm D n →ₗ[ℤ] Q (A := A) L M n :=
  linear (AddMonoidHom.mk' (descend D L M n) (by
    intro m k
    apply LinearMap.ext
    intro c
    obtain ⟨a,rfl⟩ := proj_surj D n c
    rw [LinearMap.add_apply,descend_proj,descend_proj,descend_proj]
    letI := M.actions.rightModule n
    exact (congrArg (relations (P := total A) M L n).mkQ
      (P103.BalancedTensor.tmul_add (R := GroupRing x) (show CoverChains x n from a) (show V x L from m) k)).trans
        (map_add _ _ _)))

def toQ (n : ℕ) : (singT D L).X n →ₗ[ℤ] Q (A := A) L M n :=
  (rel L x (RepTerm D n)).liftQ (linear (TensorProduct.lift (pairing D L M n)).toAddMonoidHom)
    (by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,m,c,rfl⟩
      obtain ⟨a,rfl⟩ := proj_surj D n c
      apply LinearMap.mem_ker.mpr
      rw [map_sub,sub_eq_zero]
      change descend D L M n m ((RepTerm D n).ρ g (proj D n a)) =
        descend D L M n (transport L (pathClass g) m) (proj D n a)
      rw [← proj_deck D L M,descend_proj,descend_proj]
      exact ((HSingLocalCover.action (total A) x M L g).2.2 n a).1 m)

lemma toQ_dot (n : ℕ) (m : fiber L x) (a : CoverChains x n) :
    toQ D L M n (dot D L n m a) = dotTensor (P := total A) M L m a :=
  descend_proj D L M n m a

lemma fromQ_dot (n : ℕ) (m : fiber L x) (a : CoverChains x n) :
    fromQ D L M n (dotTensor (P := total A) M L m a) = dot D L n m a := rfl

lemma dot_induction (n : ℕ) {P : (singT D L).X n → Prop}
    (h : ∀ m a, P (dot D L n m a)) (add : ∀ c d, P c → P d → P (c+d)) (z) : P z := by
  obtain ⟨c,rfl⟩ := (rel L x (RepTerm D n)).mkQ_surjective z
  induction c using TensorProduct.inductionOn with
  | tmul m c =>
    obtain ⟨a,rfl⟩ := proj_surj D n c
    exact h m a
  | add c d hc hd =>
    rw [map_add]
    exact add _ _ hc hd

def tensorCoordinates (n : ℕ) : (singT D L).X n ≃ₗ[ℤ] RelativeChain (total A) L n := by
  let e : (singT D L).X n ≃ₗ[ℤ] Q (A := A) L M n :=
    { toQ D L M n with
      invFun := fromQ D L M n
      left_inv := by
        change ∀ z, fromQ D L M n (toQ D L M n z) = z
        refine dot_induction D L n (P := fun z => fromQ D L M n (toQ D L M n z) = z) ?_ ?_
        · intro m a
          rw [toQ_dot,fromQ_dot]
        · intro c d hc hd
          rw [map_add,map_add,hc,hd]
      right_inv := by
        intro z
        change toQ D L M n (fromQ D L M n z) = z
        obtain ⟨z,rfl⟩ := (relations (P := total A) M L n).mkQ_surjective z
        letI := M.actions.rightModule n
        induction z using P103.BalancedTensor.induction_on with
        | h0 => rw [map_zero, (fromQ D L M n).map_zero, (toQ D L M n).map_zero]
        | ht a m => exact toQ_dot D L M n m a
        | ha c d hc hd => rw [map_add,map_add,map_add,hc,hd] }
  exact e.trans (R.chains n).toIntLinearEquiv

lemma send (n : ℕ) (m : fiber L x) (a : CoverChains x n) :
    tensorCoordinates D L M R n (dot D L n m a) =
    R.chains n (dotTensor (P := total A) M L m a) :=
  congrArg (R.chains n) (toQ_dot D L M n m a)

lemma tensor_diff (n : ℕ) (c : (singT D L).X (n+1)) :
    tensorCoordinates D L M R n ((singT D L).d (n+1) n c) =
    relativeBoundary (total A) L n (tensorCoordinates D L M R (n+1) c) := by
  induction c using dot_induction D L (n+1) with
  | h m a =>
    have he : (singT D L).d (n+1) n (dot D L (n+1) m a) =
        dot D L n m (P202Specs.SingularChains.boundary ℤ ℤ (CoverCat x) n a) :=
      congrArg (fun z : RepTerm D n => (rel L x (RepTerm D n)).mkQ (m ⊗ₜ[ℤ] z))
        (congrArg (fun k => k a) ((projection (chainFunctor ℤ ℤ) (total D.sub)).comm (n+1) n))
    rw [he,send,send,R.differential]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
end BT

theorem prove_comparison : comparison.{u,v} := by
  intro X _ _ _ A x L
  refine ⟨HCellularCover.existsLifted A x,?_⟩
  intro _ D
  obtain ⟨⟨M⟩,_,hr⟩ := @HSingLocalCover.comparison.{u,v} (total A) (inferInstanceAs (CWStructure X)) (inferInstanceAs (ConnectedSpace X)) x
  obtain ⟨R⟩ := hr M L
  obtain ⟨W⟩ := modelOfCoordinates D L M R {
    s := BT.tensorCoordinates D L M R
    z := dualCoordinates D L M R
    ds := BT.tensor_diff D L M R
    dz := dual_diff D L M R
    eval := fun n f a => (dual_apply D L M R n f a).symm
    send := BT.send D L M R }
  exact ⟨W,fun n => ⟨(W.tensor.toHomologyIso n).isIso_hom,(W.hom.toHomologyIso n).isIso_hom⟩⟩

namespace Natural
open SubgroupCover (mkClass sheet)
open P202.Topology.SubgroupCoverConstruction
open Path.Homotopic.Quotient
variable [ConnectedSpace Y] (f : CellularMap X Y) (p : PathClass y (f.map x))

def pathMap (z : Total x) : Total y :=
  mkClass ⊥ (p.trans (z.2.out.map f.map))

lemma pathMap_mk {z : X} (a : PathClass x z) :
    pathMap f p (mkClass ⊥ a) = mkClass ⊥ (p.trans (a.map f.map)) := by
  have hh : (mkClass ⊥ a).2.out = a := HCover.class_injective
    (congrArg (Sigma.mk z) (Quotient.out_eq (mkClass ⊥ a).2))
  unfold pathMap
  rw [hh]

lemma map_path_trans {z w : X} (a : PathClass x z) (b : PathClass z w) :
    (a.trans b).map f.map = (a.map f.map).trans (b.map f.map) := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
    induction b using Path.Homotopic.Quotient.ind with | mk b =>
      exact congrArg Path.Homotopic.Quotient.mk (a.map_trans b f.map.continuous)

lemma continuous_pathMap : Continuous (pathMap f p) := by
  obtain ⟨hl,_,hs⟩ := HCellCover.localConditions X
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨w,b,U,hU,_,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  obtain ⟨⟨z,a⟩,rfl⟩ := (HCover.identification x).2 q
  change pathMap f p (mkClass ⊥ a) ∈ sheet ⊥ b U at hq
  rw [pathMap_mk] at hq
  obtain ⟨V,hz,hVU,hV⟩ := neighborhoodBasis X hs z (f.map ⁻¹' U)
    (hU.1.preimage f.map.continuous) (sheet_endpoint_mem ⊥ b hq)
  apply Filter.mem_of_superset ((sheet_isOpen ⊥ a hV hz).mem_nhds (center_mem_sheet ⊥ a hz))
  intro r hr
  obtain ⟨η,hη,e⟩ := hr
  change pathMap f p r ∈ sheet ⊥ b U
  rw [← e,pathMap_mk,map_path_trans,← trans_assoc,← sheet_recenter ⊥ b _ hq]
  exact ⟨η.map f.map.continuous,fun t => hVU (hη t),rfl⟩

lemma pathMap_base :
    pathMap f p (mkClass ⊥ (refl x)) = mkClass ⊥ p := by
  rw [pathMap_mk]
  exact congrArg (mkClass ⊥) (trans_refl p)

lemma path_equation {φ : Pi1 X x →* Pi1 Y y}
    (hφ : HCellularCover.Expected.Intertwines ⟨pathMap f p, continuous_pathMap f p⟩ φ)
    (g : Pi1 X x) :
    p.trans ((pathClass g).map f.map) = (pathClass (φ g)).trans p := by
  have h := hφ g (mkClass ⊥ (refl x))
  change pathMap f p (prepend g (mkClass ⊥ (refl x))) =
    prepend (φ g) (pathMap f p (mkClass ⊥ (refl x))) at h
  rw [HCover.prependClass,trans_refl,pathMap_base,pathMap_mk,HCover.prependClass] at h
  exact HCover.class_injective h


variable {D L} (W : Model D L)

abbrev pack (i : ℕ) := (BT.tensorCoordinates D L W.M W.R i).trans (W.s i).symm
abbrev readS (i : ℕ) := (W.z i).trans (dualCoordinates D L W.M W.R i).symm

def pairing {b : X} (L : integral.{v,u} X) (V : RSpace b) :
    fiber L b →ₗ[ℤ] V →ₗ[ℤ] balanced L b V := by
  let F (m : fiber L b) := BT.linear ((rel L b V).mkQ.toAddMonoidHom.comp
    (TensorProduct.mk ℤ (fiber L b) V m).toAddMonoidHom)
  refine BT.linear (AddMonoidHom.mk' F ?_)
  intro m k
  apply LinearMap.ext
  intro c
  change (rel L b V).mkQ ((m+k) ⊗ₜ[ℤ] c) =
    (rel L b V).mkQ (m ⊗ₜ[ℤ] c) + (rel L b V).mkQ (k ⊗ₜ[ℤ] c)
  rw [TensorProduct.add_tmul,map_add]

def cin (i : ℕ) (m : fiber L x) : C D i →ₗ[ℤ] W.cell.X i :=
  (W.t i).symm.toLinearMap.comp (pairing L ((cellularRep D).X i) m)
def sinput (i : ℕ) (m : fiber L x) : (Sing D.sub).X i →ₗ[ℤ] W.sing.X i :=
  (pack W i).toLinearMap.comp (pairing L ((singularRep D).X i) m)

lemma pack_dot (i : ℕ) (m : fiber L x) (a : CoverChains x i) :
    W.s i (sinput W i m (proj D i a)) =
      W.R.chains i (dotTensor (P := total A) W.M L m a) := by
  change W.s i ((W.s i).symm (BT.tensorCoordinates D L W.M W.R i (BT.dot D L i m a))) = _
  rw [LinearEquiv.apply_symm_apply,BT.send]

lemma readS_apply (i : ℕ) (z : W.co.X i) (a : CoverChains x i) :
    (readS W i z).val (proj D i a) = (W.R.cochains i (W.z i z)).val a := by
  refine (dual_apply D L W.M W.R i (readS W i z) a).symm.trans ?_
  unfold readS
  rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]

lemma compareT (i : ℕ) (m : fiber L x) (c : C D i) :
    W.tensor.hom.f i (cin W i m c) = sinput W i m (W.p.e.hom.f i c) := by
  obtain ⟨a,ha⟩ := proj_surj D i (W.p.e.hom.f i c)
  apply (W.s i).injective
  refine (W.pushPure i m c a ha.symm).trans ?_
  exact (pack_dot W i m a).symm.trans (congrArg (fun k => W.s i (sinput W i m k)) ha)

lemma compareH (i : ℕ) (z : W.co.X i) (c : C D i) :
    (W.h i (W.hom.hom.f i z)).val c = (readS W i z).val (W.p.e.hom.f i c) := by
  obtain ⟨a,ha⟩ := proj_surj D i (W.p.e.hom.f i c)
  exact (W.eval i z c a ha.symm).trans ((readS_apply W i z a).symm.trans
    (congrArg (readS W i z).val ha))

lemma cin_ext {i : ℕ} {Z : ModuleCat.{max u v} ℤ} {a b : W.cell.X i ⟶ Z}
    (h : ∀ m c, a (cin W i m c) = b (cin W i m c)) : a = b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨z,rfl⟩ := (W.t i).symm.surjective z
  obtain ⟨z,rfl⟩ := (balance D L i).mkQ_surjective z
  induction z using TensorProduct.inductionOn with
  | tmul m c => exact h m c
  | add c d hc hd => rw [map_add,map_add,map_add,map_add,hc,hd]

lemma cin_d (i j : ℕ) (m : fiber L x) (c : C D i) :
    W.cell.d i j (cin W i m c) = cin W j m ((CCell D.sub).d i j c) := by
  by_cases h : (ComplexShape.down ℕ).Rel i j
  · change j+1 = i at h
    subst i
    rw [show (CCell D.sub).d (j+1) j = CellChains.boundary D.sub ℤ ℤ j from ChainComplex.of_d _ _ j]
    exact (LinearEquiv.eq_symm_apply _).mpr (W.dt j m c)
  · rw [W.cell.shape i j h,(CCell D.sub).shape i j h]
    exact (map_zero _).symm

lemma hout_d (i j : ℕ) (z : W.dual.X j) (c : C D i) :
    (W.h i (W.dual.d j i z)).val c = (W.h j z).val ((CCell D.sub).d i j c) := by
  by_cases h : (ComplexShape.down ℕ).Rel i j
  · change j+1 = i at h
    subst i
    rw [show (CCell D.sub).d (j+1) j = CellChains.boundary D.sub ℤ ℤ j from ChainComplex.of_d _ _ j]
    exact W.dh j z c
  · rw [W.dual.shape j i h,(CCell D.sub).shape i j h]; change (W.h i 0).val c = _; rw [map_zero]
    exact (map_zero _).symm

lemma sinput_d (i j : ℕ) (m : fiber L x) (c : (Sing D.sub).X i) :
    W.sing.d i j (sinput W i m c) = sinput W j m ((Sing D.sub).d i j c) := by
  by_cases h : (ComplexShape.down ℕ).Rel i j
  · change j+1 = i at h
    subst i
    apply (W.s j).injective
    rw [W.ds]
    change relativeBoundary _ _ _ (W.s _ ((W.s _).symm _)) = W.s _ ((W.s _).symm _)
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact (BT.tensor_diff D L W.M W.R j _).symm
  · rw [W.sing.shape i j h,(Sing D.sub).shape i j h]
    exact (map_zero _).symm

lemma readS_d (i j : ℕ) (z : W.co.X j) (c : (Sing D.sub).X i) :
    (readS W i (W.co.d j i z)).val c = (readS W j z).val ((Sing D.sub).d i j c) := by
  by_cases h : (ComplexShape.down ℕ).Rel i j
  · change j+1 = i at h
    subst i
    have e : readS W (j+1) (W.co.d j (j+1) z) = (singH D L).d j (j+1) (readS W j z) := by
      apply (dualCoordinates D L W.M W.R (j+1)).injective
      rw [dual_diff]
      simp only [readS,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,W.dz]
    rw [e]
    rfl
  · rw [W.co.shape j i h,(Sing D.sub).shape i j h]; change (readS W i 0).val c = _; rw [map_zero]
    exact (map_zero _).symm

variable {K : integral.{v,u} Y} {φ : Pi1 X x →* Pi1 Y y}
  {E : Lifted B y} (U : Model E K)
  (α : fiber L x →ₗ[ℤ] fiber K y) (β : fiber K y →ₗ[ℤ] fiber L x)

def forward (φ : Pi1 X x →* Pi1 Y y) (α : fiber L x →ₗ[ℤ] fiber K y) :=
  ∀ g m, α (transport L (pathClass g) m) = transport K (pathClass (φ g)) (α m)

def backward (φ : Pi1 X x →* Pi1 Y y) (β : fiber K y →ₗ[ℤ] fiber L x) :=
  ∀ g m, β ((transport K (pathClass (φ g))).symm m) = (transport L (pathClass g)).symm (β m)

def tensorArrow {V : RSpace x} {Z : RSpace y} (h : forward (L := L) (K := K) φ α)
    (a : V →ₗ[ℤ] Z) (ha : ∀ g c, a (V.ρ g c) = Z.ρ (φ g) (a c)) :
    balanced L x V →ₗ[ℤ] balanced K y Z :=
  (rel L x V).mapQ (rel K y Z) (BT.linear (TensorProduct.map α a).toAddMonoidHom) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,m,c,rfl⟩
    apply Submodule.mem_comap.mpr
    rw [map_sub]
    change (α m) ⊗ₜ[ℤ] a (V.ρ g c) - α (transport L (pathClass g) m) ⊗ₜ[ℤ] a c ∈ rel K y Z
    rw [ha,h]
    exact Submodule.subset_span ⟨φ g,α m,a c,rfl⟩)

def dualArrow {V : RSpace x} {Z : RSpace y} (h : backward (L := L) (K := K) φ β)
    (a : V →ₗ[ℤ] Z) (ha : ∀ g c, a (V.ρ g c) = Z.ρ (φ g) (a c)) :
    ↥(eqMaps K y Z) →ₗ[ℤ] ↥(eqMaps L x V) where
  toFun f := ⟨β.comp (f.val.comp a), by
    intro g c
    simp only [LinearMap.comp_apply,ha]
    exact (congrArg β (f.property (φ g) (a c))).trans (h g _)⟩
  map_add' := by
    intro f k
    apply Subtype.ext
    apply LinearMap.ext
    intro c
    exact β.map_add _ _
  map_smul' := by
    intro r f
    apply Subtype.ext
    apply LinearMap.ext
    intro c
    exact map_zsmul β r (f.val (a c))
variable (F : CCell D.sub ⟶ CCell E.sub)
  (hF : ∀ g n, leftC D.act g n ≫ F.f n = F.f n ≫ leftC E.act (φ g) n)
  (S : Sing D.sub ⟶ Sing E.sub)
  (H : _root_.Homotopy (W.p.e.hom ≫ S) (F ≫ U.p.e.hom))
  (hH : ∀ g i j, leftC D.act g i ≫ H.hom i j = H.hom i j ≫ (leftS E.act (φ g)).f j)

include hF hH in
lemma tensor_square (hα : forward (L := L) (K := K) φ α)
    (k : W.sing ⟶ U.sing)
    (hk : ∀ i m c, k.f i (sinput W i m c) = sinput U i (α m) (S.f i c)) :
    ∃ g : W.cell ⟶ U.cell,
      (∀ i m c, g.f i (cin W i m c) = cin U i (α m) (F.f i c)) ∧
      Nonempty (_root_.Homotopy (W.tensor.hom ≫ k) (g ≫ U.tensor.hom)) := by
  let G (i : ℕ) : W.cell.X i ⟶ U.cell.X i := ModuleCat.ofHom
    ((U.t i).symm.toLinearMap.comp ((tensorArrow (V := (cellularRep D).X i)
      (Z := (cellularRep E).X i) α hα (F.f i).hom
      (fun g c => congrArg (fun l => l c) (hF g i))).comp (W.t i).toLinearMap))
  have Gc (i m c) : G i (cin W i m c) = cin U i (α m) (F.f i c) := by
    change (U.t i).symm (tensorArrow (V := (cellularRep D).X i) (Z := (cellularRep E).X i) α hα (F.f i).hom (fun g c => congrArg (fun l => l c) (hF g i)) (W.t i ((W.t i).symm _))) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  let g : W.cell ⟶ U.cell :=
    { f := G
      comm' := by
        intro i j _
        apply cin_ext W
        intro m c
        simp only [ModuleCat.comp_apply,Gc,cin_d]
        exact congrArg (cin U j (α m)) (congrArg (fun l => l c) (F.comm i j)) }
  let J (i j : ℕ) : W.cell.X i ⟶ U.sing.X j := ModuleCat.ofHom
    ((pack U j).toLinearMap.comp ((tensorArrow (V := (cellularRep D).X i)
      (Z := (singularRep E).X j) α hα (H.hom i j).hom
      (fun g c => congrArg (fun l => l c) (hH g i j))).comp (W.t i).toLinearMap))
  have Jc (i j m c) : J i j (cin W i m c) = sinput U j (α m) (H.hom i j c) := by
    change pack U j (tensorArrow (V := (cellularRep D).X i) (Z := (singularRep E).X j) α hα (H.hom i j).hom (fun g c => congrArg (fun l => l c) (hH g i j)) (W.t i ((W.t i).symm _))) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨g,Gc,⟨⟨J,?_,?_⟩⟩⟩
  · intro i j h
    apply cin_ext W
    intro m c
    rw [Jc,H.zero i j h]
    exact map_zero _
  · intro i
    apply cin_ext W
    intro m c
    have e := congrArg (fun l => l c) (H.comm i)
    let j := (ComplexShape.down ℕ).next i
    let l := (ComplexShape.down ℕ).prev i
    change S.f i (W.p.e.hom.f i c) =
      H.hom j i ((CCell D.sub).d i j c) + (Sing E.sub).d l i (H.hom i l c) +
        U.p.e.hom.f i (F.f i c) at e
    change k.f i (W.tensor.hom.f i (cin W i m c)) =
      J j i (W.cell.d i j (cin W i m c)) + U.sing.d l i (J i l (cin W i m c)) +
        U.tensor.hom.f i (G i (cin W i m c))
    rw [compareT,hk,Gc,compareT,cin_d,Jc,Jc,sinput_d,e,map_add,map_add]


lemma hout_ext {i : ℕ} {Z : ModuleCat.{max u v} ℤ} {a b : Z ⟶ W.dual.X i}
    (h : ∀ z c, (W.h i (a z)).val c = (W.h i (b z)).val c) : a = b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact (W.h i).injective (Subtype.ext (LinearMap.ext (h z)))

include hF hH in
lemma dual_square (hβ : backward (L := L) (K := K) φ β)
    (k : U.co ⟶ W.co)
    (hk : ∀ i z c, (readS W i (k.f i z)).val c = β ((readS U i z).val (S.f i c))) :
    ∃ g : U.dual ⟶ W.dual,
      (∀ i z c, (W.h i (g.f i z)).val c = β ((U.h i z).val (F.f i c))) ∧
      Nonempty (_root_.Homotopy (U.hom.hom ≫ g) (k ≫ W.hom.hom)) := by
  let G (i : ℕ) : U.dual.X i ⟶ W.dual.X i := ModuleCat.ofHom
    ((W.h i).symm.toLinearMap.comp ((dualArrow (V := (cellularRep D).X i)
      (Z := (cellularRep E).X i) β hβ (F.f i).hom
      (fun g c => congrArg (fun l => l c) (hF g i))).comp (U.h i).toLinearMap))
  have Gc (i z c) : (W.h i (G i z)).val c = β ((U.h i z).val (F.f i c)) := by
    change (W.h i ((W.h i).symm _)).val c = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  let g : U.dual ⟶ W.dual :=
    { f := G
      comm' := by
        intro j i _
        apply hout_ext W
        intro z c
        simp only [ModuleCat.comp_apply,Gc,hout_d]
        exact congrArg (fun d => β ((U.h j z).val d)) (congrArg (fun l => l c) (F.comm i j).symm) }
  let J (j i : ℕ) : U.co.X j ⟶ W.dual.X i := ModuleCat.ofHom
    ((W.h i).symm.toLinearMap.comp ((dualArrow (V := (cellularRep D).X i)
      (Z := (singularRep E).X j) β hβ (H.hom i j).hom
      (fun g c => congrArg (fun l => l c) (hH g i j))).comp (readS U j).toLinearMap))
  have Jc (j i z c) : (W.h i (J j i z)).val c = β ((readS U j z).val (H.hom i j c)) := by
    change (W.h i ((W.h i).symm _)).val c = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨g,Gc,⟨_root_.Homotopy.symm ⟨J,?_,?_⟩⟩⟩
  · intro j i h
    apply hout_ext W
    intro z c
    rw [Jc,H.zero i j h]
    change β ((readS U j z).val 0) = (W.h i 0).val c
    rw [map_zero,map_zero,map_zero]
    rfl
  · intro i
    apply hout_ext W
    intro z c
    let j := (ComplexShape.down ℕ).next i
    let l := (ComplexShape.down ℕ).prev i
    have e := congrArg (fun r => r c) (H.comm i)
    change S.f i (W.p.e.hom.f i c) =
      H.hom j i ((CCell D.sub).d i j c) + (Sing E.sub).d l i (H.hom i l c) +
        U.p.e.hom.f i (F.f i c) at e
    change (W.h i (W.hom.hom.f i (k.f i z))).val c =
      (W.h i (J l i (U.co.d i l z) + W.dual.d j i (J i j z) +
        G i (U.hom.hom.f i z))).val c
    have plus (a b : W.dual.X i) : (W.h i (a+b)).val c =
        (W.h i a).val c + (W.h i b).val c := by rw [map_add]; rfl
    rw [compareH,hk,e,plus,plus,Jc,hout_d,Jc,Gc,compareH,readS_d]
    simp only [map_add]
    rw [add_comm (β ((readS U i z).val (H.hom j i ((CCell D.sub).d i j c))))]

variable (hf : Set.MapsTo f.map A.carrier B.carrier)
abbrev base (hf : Set.MapsTo f.map A.carrier B.carrier) := onTotal A B f hf
variable (η : L ⟶ pullback (base f hf).map K) (θ : pullback (base f hf).map K ⟶ L)

def directTerm (i : ℕ) : W.sing.X i ⟶ U.sing.X i :=
  ModuleCat.ofHom (BT.linear (AddMonoidHom.mk' (fun c => (U.s i).symm
    (relativePush (L := L) (K := K) (base f hf) η i (W.s i c)))
    (by intros; rw [map_add,map_add,map_add])))

lemma directTerm_apply (i : ℕ) (c : W.sing.X i) :
    U.s i (directTerm f W U hf η i c) =
    relativePush (L := L) (K := K) (base f hf) η i (W.s i c) :=
  (U.s i).apply_symm_apply _

def direct : W.sing ⟶ U.sing where
  f := directTerm f W U hf η
  comm' := by
    intro i j hij
    change j+1 = i at hij
    subst i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply (U.s j).injective
    change U.s j (U.sing.d (j+1) j (directTerm f W U hf η (j+1) c)) =
      U.s j (directTerm f W U hf η j (W.sing.d (j+1) j c))
    rw [U.ds,directTerm_apply,directTerm_apply,W.ds]
    exact (((Compare.pairs (total A) L j).2 (B := K) (base f hf)).1 η).1 (W.s (j+1) c)

def inverse : U.co ⟶ W.co where
  f i := ModuleCat.ofHom (BT.linear (AddMonoidHom.mk' (fun c => (W.z i).symm (relativePull (L := L) (K := K) (base f hf) θ i (U.z i c))) (by intros; rw [map_add,map_add,map_add])))
  comm' := by
    intro i j hij
    change i+1 = j at hij
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply (W.z (i+1)).injective
    change W.z (i+1) (W.co.d i (i+1) ((W.z i).symm (relativePull (L := L) (K := K) (base f hf) θ _ (U.z _ c)))) =
      W.z (i+1) ((W.z (i+1)).symm (relativePull (L := L) (K := K) (base f hf) θ _ (U.z _ (U.co.d _ _ c))))
    rw [W.dz,U.dz,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact (((Compare.pairs (total A) L i).2 (B := K) (base f hf)).2 θ).1 _

def pushCoeff : fiber L x →ₗ[ℤ] fiber K y :=
  (transport K p).symm.toLinearMap.comp (η.app ⟨x⟩).hom
def pullCoeff : fiber K y →ₗ[ℤ] fiber L x :=
  (θ.app ⟨x⟩).hom.comp (transport K p).toLinearMap

omit [CWStructure Y] [ConnectedSpace Y] in
lemma transT {a b c : Y} (K : integral.{v,u} Y) (p : PathClass a b) (q : PathClass b c) :
    transport K (p.trans q) = (transport K p).trans (transport K q) :=
  Top03.LocalSystem.transport_trans K p q

variable (hφ : HCellularCover.Expected.Intertwines ⟨pathMap f p, continuous_pathMap f p⟩ φ)
include hφ in
lemma push_loop : forward (L := L) (K := K) φ (pushCoeff f p hf η) := by
  intro g m
  have h := Top03.LocalSystem.hom_naturality η (pathClass g) m
  change η.app ⟨x⟩ (transport L (pathClass g) m) =
    transport K ((pathClass g).map f.map) (η.app ⟨x⟩ m) at h
  apply (transport K p).injective
  change transport K p ((transport K p).symm (η.app ⟨x⟩ _)) = _
  rw [LinearEquiv.apply_symm_apply,h]
  have e := congrArg (fun l => transport K l (pushCoeff f p hf η m)) (path_equation f p hφ g)
  rw [transT,transT,
    LinearEquiv.trans_apply,LinearEquiv.trans_apply] at e
  exact (congrArg (transport K ((pathClass g).map f.map))
    ((transport K p).apply_symm_apply (η.app ⟨x⟩ m))).symm.trans e

include hφ in
lemma pull_loop : backward (L := L) (K := K) φ (pullCoeff f p hf θ) := by
  intro g m
  let a := (transport K (pathClass (φ g))).symm m
  have e := congrArg (fun l => transport K l a) (path_equation f p hφ g)
  rw [transT,transT,
    LinearEquiv.trans_apply,LinearEquiv.trans_apply] at e
  unfold a at e
  rw [LinearEquiv.apply_symm_apply] at e
  apply (transport L (pathClass g)).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (Top03.LocalSystem.hom_naturality θ (pathClass g) (transport K p a)).symm.trans
    (congrArg (θ.app ⟨x⟩) e)


open Top03Specs.LocalSingular (postcompose vertex)
open private liftPath liftPath_spec from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.UniversalCoverChainModel

def baseSimplex {n : ℕ} (t : Simplex (CoverCat x) n) : Simplex (TopCat.of X) n :=
  postcompose (TopCat.ofHom (show C(Total x,X) from
    ⟨π x,(P202.Topology.covering_to_library (HCellCover.deckOrbit x).1).continuous⟩)) t

abbrev single (D : Lifted A x) (n : ℕ) (t : Simplex (CoverCat x) n) :=
  proj D n (Finsupp.single t 1)

lemma sing_ext {Z : Type*} [AddCommGroup Z] [Module ℤ Z] (n : ℕ)
    (a b : (Sing D.sub).X n →ₗ[ℤ] Z)
    (h : ∀ t, a (single D n t) = b (single D n t)) (c : (Sing D.sub).X n) :
    a c = b c := by
  obtain ⟨d,rfl⟩ := proj_surj D n c
  have he : a.comp (proj D n).hom = b.comp (proj D n).hom := by
    apply Finsupp.lhom_ext
    intro t k
    rw [← Finsupp.smul_single_one t k,LinearMap.map_smul,LinearMap.map_smul]
    congr 1
    exact h t
  exact DFunLike.congr_fun he d

variable (a : CellularMap (Total x) (Total y)) (ha : Set.MapsTo a.map D.sub.carrier E.sub.carrier)
  (ea : a.map = ⟨pathMap f p,continuous_pathMap f p⟩)

lemma push_single (n : ℕ) (t : Simplex (CoverCat x) n) :
    (CellComparison.push D.sub E.sub a ha).f n (single D n t) =
      single E n (postcompose (TopCat.ofHom a.map) t) := by
  let r := onTotal D.sub E.sub a ha
  let q := projection (chainFunctor ℤ ℤ) (total D.sub)
  change (q.f n ≫ (P202Specs.RelativeSingularChains.relativeMap (chainFunctor ℤ ℤ) r).f n)
    (Finsupp.single t 1) = _
  rw [← comp_f,projection_map,comp_f]
  change proj E n (Finsupp.mapDomain (postcompose (TopCat.ofHom a.map)) (Finsupp.single t (1 : ℤ))) = _
  rw [Finsupp.mapDomain_single]

include ea in
lemma lift_formula (n : ℕ) (t : Simplex (CoverCat x) n) :
    let s := baseSimplex t
    let u := postcompose (TopCat.ofHom a.map) t
    ∃ (r : Lift (P := total A) x s)
      (w : Lift (P := total B) y (postcompose (base f hf).map s))
      (q : PathClass x (vertex s 0)), r.val = t ∧ w.val = u ∧
      (pathPoint q).val = vertex r.val 0 ∧
      (pathPoint (p.trans (q.map f.map))).val = vertex w.val 0 := by
  let s := baseSimplex t
  let r : Lift (P := total A) x s := ⟨t,fun _ => rfl⟩
  let u := postcompose (TopCat.ofHom a.map) t
  have hw : Top03.SingularSimplexLifts.IsLift (E := CoverCat y) (endpoint y)
      (postcompose (base f hf).map s) u := by
    intro z
    change π y (a.map (simplexEquiv (CoverCat x) n t z)) = _
    rw [ea]
    rfl
  let q := liftPath r
  refine ⟨r,⟨u,hw⟩,q,rfl,rfl,liftPath_spec r,?_⟩
  change mkClass ⊥ (p.trans (q.map f.map)) = a.map (vertex t 0)
  rw [ea,← pathMap_mk]
  exact congrArg (pathMap f p) (liftPath_spec r)

include ea in
lemma direct_compat (i : ℕ) (m : fiber L x) (c : (Sing D.sub).X i) :
    (direct f W U hf η).f i (sinput W i m c) =
      sinput U i (pushCoeff f p hf η m) ((CellComparison.push D.sub E.sub a ha).f i c) := by
  refine sing_ext (D := D) i (((direct f W U hf η).f i).hom.comp (sinput W i m))
    ((sinput U i (pushCoeff f p hf η m)).comp ((CellComparison.push D.sub E.sub a ha).f i).hom) ?_ c
  intro t
  obtain ⟨r,w,q,hr,hw,hq,he⟩ := lift_formula f p hf a ea i t
  change (direct f W U hf η).f i (sinput W i m (single D i t)) =
    sinput U i _ ((CellComparison.push D.sub E.sub a ha).f i (single D i t))
  rw [push_single,← hw]
  conv_lhs => rw [← hr]
  apply (U.s i).injective
  change U.s i ((U.s i).symm (relativePush (L := L) (K := K) (base f hf) η i (W.s i _))) = _
  unfold single
  rw [LinearEquiv.apply_symm_apply,pack_dot,pack_dot]
  refine (congrArg (relativePush (L := L) (K := K) (base f hf) η i)
    (W.R.send i _ r q hq m)).trans ?_
  refine Eq.trans ?_ (U.R.send i _ w _ he _).symm
  change HSingLocalCover.project (total B) K i (LocalSystems.push (L := L) (K := K) (base f hf).map η i _) = _
  rw [Compare.push_gen]
  apply congrArg (fun z => HSingLocalCover.project (total B) K i
    (generator K (postcompose (base f hf).map (baseSimplex t)) z))
  refine (Top03.LocalSystem.hom_naturality η q m).trans ?_
  rw [transT,LinearEquiv.trans_apply]
  exact congrArg (transport K (q.map f.map)) ((transport K p).apply_symm_apply _).symm

include ea in
lemma inverse_compat (i : ℕ) (z : U.co.X i) (c : (Sing D.sub).X i) :
    (readS W i ((inverse f W U hf θ).f i z)).val c =
      pullCoeff f p hf θ ((readS U i z).val ((CellComparison.push D.sub E.sub a ha).f i c)) := by
  refine sing_ext (D := D) i (readS W i ((inverse f W U hf θ).f i z)).val
    ((pullCoeff f p hf θ).comp ((readS U i z).val.comp ((CellComparison.push D.sub E.sub a ha).f i).hom)) ?_ c
  intro t
  obtain ⟨r,w,q,hr,hw,hq,he⟩ := lift_formula f p hf a ea i t
  change (readS W i ((inverse f W U hf θ).f i z)).val (single D i t) =
    pullCoeff f p hf θ ((readS U i z).val ((CellComparison.push D.sub E.sub a ha).f i (single D i t)))
  rw [push_single,← hw]
  conv_lhs => rw [← hr]
  unfold single
  rw [readS_apply,readS_apply]
  have e : W.z i ((inverse f W U hf θ).f i z) =
      relativePull (L := L) (K := K) (base f hf) θ i (U.z i z) := LinearEquiv.apply_symm_apply _ _
  rw [e,W.R.eval i _ r q hq,U.R.eval i _ w _ he]
  apply (transport L q).injective
  refine ((transport L q).apply_symm_apply _).trans ?_
  let b := (U.z i z).val (postcompose (base f hf).map (baseSimplex t))
  have h := Top03.LocalSystem.hom_naturality θ q ((transport K (q.map f.map)).symm b)
  change θ.app ⟨vertex (baseSimplex t) 0⟩ (transport K (q.map f.map) _) = _ at h
  rw [LinearEquiv.apply_symm_apply] at h
  change _ = transport L q (θ.app ⟨x⟩ (transport K p ((transport K (p.trans (q.map f.map))).symm b)))
  rw [transT,LinearEquiv.symm_trans_apply,LinearEquiv.apply_symm_apply]
  exact h

end Natural
open Natural
theorem prove_naturality : naturality.{u,v} := by
  intro X Y _ _ _ _ _ _ A B x y _ _ D E L K W U f hf
  obtain ⟨_,hp,_⟩ := HCellCover.localConditions Y
  let p : PathClass y (f.map x) := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y (f.map x))
  let l : C(Total x,Total y) := ⟨pathMap f p,continuous_pathMap f p⟩
  obtain ⟨φ,hφ,_,a,ea,ha,F,hF,H,hH⟩ :=
    (HCellularCover.naturality D E W.p U.p f hf).2 l (fun _ => rfl)
  have hF' (g : Pi1 X x) (n : ℕ) :
      leftC D.act g n ≫ F.f n = F.f n ≫ leftC E.act (φ g) n := by
    rw [hF]
    unfold leftC layerPush
    rw [← Functor.map_comp,← Functor.map_comp]
    apply congrArg
    apply P202Specs.RelativeSingularChains.PairMap.ext
    ext z
    apply Subtype.ext
    change a.map ((D.act.act g).map z.val) = (E.act.act (φ g)).map (a.map z.val)
    rw [D.deck,E.deck,ea]
    exact hφ g z.val
  refine ⟨a,ha,p,?_,?_,?_,?_⟩
  · intro z; rw [ea]; rfl
  · rw [ea]; exact pathMap_base f p
  · intro η
    obtain ⟨g,hg,h⟩ := tensor_square W U _ F hF' _ H hH (push_loop f p hf η hφ)
      (direct f W U hf η) (direct_compat f p W U hf η a ha ea)
    refine ⟨g,direct f W U hf η,?_,fun n c => LinearEquiv.apply_symm_apply _ _,h⟩
    intro n m c
    rw [← hF]
    exact (LinearEquiv.eq_symm_apply _).mp (hg n m c)
  · intro θ
    obtain ⟨g,hg,h⟩ := dual_square W U _ F hF' _ H hH (pull_loop f p hf θ hφ)
      (inverse f W U hf θ) (inverse_compat f p W U hf θ a ha ea)
    refine ⟨g,inverse f W U hf θ,?_,fun n z => LinearEquiv.apply_symm_apply _ _,h⟩
    intro n z c
    rw [← hF]
    exact hg n z c

end JointTopology.Homotopy.C3_7
