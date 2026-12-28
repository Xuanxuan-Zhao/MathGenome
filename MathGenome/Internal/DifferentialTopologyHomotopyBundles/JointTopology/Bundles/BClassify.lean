import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BClassify
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCountable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BJoinChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDisjoint
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_5

noncomputable section
namespace JointTopology.Bundles.Classification
open Specs.Geo0702.Core.Principal Set TopologicalSpace unitInterval
universe u
variable {G X P : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace P]

theorem surj (B : PrincipalBundle G X P) : Function.Surjective B.proj := by
  intro x
  obtain ⟨c,_,h⟩ := B.covers x
  exact ⟨c.section ⟨x,h⟩,c.section_proj _⟩

/-- Local sections test continuity even with an auxiliary parameter. -/
theorem descend {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z]
    (B : PrincipalBundle G X P) (a : C(T × P,Z))
    (ha : ∀ t p g, a (t,B.action.act p g) = a (t,p)) :
    ∃ f : C(T × X,Z), ∀ t p, f (t,B.proj p) = a (t,p) := by
  choose s hs using surj B
  let f (z : T × X) := a (z.1,s z.2)
  have eq (t : T) (p : P) : f (t,B.proj p) = a (t,p) := by
    obtain ⟨g,hg,_⟩ := API.uniqueAction B (s (B.proj p)) p (hs _)
    exact (ha t _ g).symm.trans (congrArg (fun q => a (t,q)) hg)
  refine ⟨⟨f,continuous_iff_continuousAt.mpr ?_⟩,eq⟩
  intro z
  obtain ⟨c,_,h⟩ := B.covers z.2
  let W : Set (T × X) := Prod.snd ⁻¹' c.baseSet
  suffices ContinuousOn f W from
    (this z h).continuousAt ((c.isOpen_baseSet.preimage continuous_snd).mem_nhds h)
  let x : W → c.baseSet := fun w => ⟨w.val.2,w.property⟩
  have hx : Continuous x := continuous_subtype_val.snd.subtype_mk _
  have hc : Continuous (fun w => c.section (x w)) :=
    continuous_subtype_val.comp (c.trivialization.symm.continuous.comp
      (hx.prodMk continuous_const))
  rw [continuousOn_iff_continuous_domRestrict]
  have e : W.domRestrict f = fun w => a (w.val.1,c.section (x w)) := by
    funext w
    rw [← eq,c.section_proj]
    rfl
  rw [e]
  exact a.continuous.comp (continuous_subtype_val.fst.prodMk hc)

def shifted (ρ : PartitionOfUnity ℕ X univ) : PartitionOfUnity ℕ+ X univ := by
  have sum (x : X) : ∑ᶠ i, ρ (Equiv.pnatEquivNat i) x = 1 := by
    rw [finsum_comp_equiv Equiv.pnatEquivNat (f := fun n => ρ n x)]
    exact ρ.sum_eq_one (mem_univ x)
  exact ⟨fun i => ρ i.natPred,ρ.locallyFinite.comp_injective PNat.natPred_injective,
    fun _ _ => ρ.nonneg _ _,fun x _ => sum x,fun x => (sum x).le⟩

section
variable (B : PrincipalBundle G X P) (c : ℕ → PrincipalChart B.proj B.action)
  (ρ : PartitionOfUnity ℕ X univ) (hρ : ρ.IsSubordinate fun n => (c n).baseSet)

include hρ in
lemma inside (p : P) (i : ℕ+) (h : 0 < ρ i.natPred (B.proj p)) :
    B.proj p ∈ (c i.natPred).baseSet :=
  hρ _ (subset_closure h.ne')

def liftPoint (p : P) : EG G where
  weight := ⟨(shifted ρ).finsupport (B.proj p), fun i => ρ i.natPred (B.proj p),
    fun _ => (shifted ρ).mem_finsupport _⟩
  nonneg _ := ρ.nonneg _ _
  total := (shifted ρ).sum_finsupport (mem_univ (B.proj p))
  label i h := ((c i.natPred).trivialization ⟨p,inside B c ρ hρ p i h⟩).2

lemma liftAct (p : P) (g : G) :
    liftPoint B c ρ hρ (B.action.act p g) =
      (EG.action G).act (liftPoint B c ρ hρ p) g := by
  apply Reindex.equal
  · ext i
    change ρ i.natPred (B.proj (B.action.act p g)) = ρ i.natPred (B.proj p)
    rw [B.proj_act]
  · intro i a b
    exact (c i.natPred).equivariant ⟨p,inside B c ρ hρ p i b⟩ g
      (inside B c ρ hρ _ i a)

lemma liftContinuous : Continuous (liftPoint B c ρ hρ) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨i, (⟨U,hU,rfl⟩ | ⟨V,hV,rfl⟩)⟩
  · exact hU.preimage ((ρ i.natPred).continuous.comp B.continuous_proj)
  let W := {p | 0 < ρ i.natPred (B.proj p)}
  have ho : IsOpen W := isOpen_lt continuous_const
    ((ρ i.natPred).continuous.comp B.continuous_proj)
  let j : W → B.proj ⁻¹' (c i.natPred).baseSet :=
    fun z => ⟨z.val,inside B c ρ hρ _ i z.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hv := ho.isOpenMap_subtype_val _ (hV.preimage
    ((c i.natPred).trivialization.continuous.comp hj).snd)
  convert hv using 1
  ext p
  constructor
  · rintro ⟨h,k⟩
    exact ⟨⟨p,h⟩,k,rfl⟩
  · rintro ⟨z,k,rfl⟩
    exact ⟨z.property,k⟩
end

theorem pullHomotopic {Y E : Type u} [TopologicalSpace Y] [TopologicalSpace E]
    (U : PrincipalBundle G Y E) (num : NumerablePrincipal U)
    (f g : C(X,Y)) (h : f.Homotopic g) :
    Nonempty (PrincipalIso (pullback U f f.continuous) (pullback U g g.continuous)) := by
  obtain ⟨H⟩ := h
  let K : C(X × I,Y) := ⟨fun z => H (z.2,z.1),H.continuous.comp continuous_swap⟩
  have m := (((Covering.principal.{u,u} U num).1.1 K).2.2)
  have h0 : (fun x => K (x,0)) = ⇑f := funext H.apply_zero
  have h1 : (fun x => K (x,1)) = ⇑g := funext H.apply_one
  rw [h0,h1] at m
  exact ⟨Covering.Over.principalIso (P := U) (f := f) (g := g) m.some⟩

theorem uniqueBase (B : PrincipalBundle G X P)
    (U : PrincipalBundle G (BG G) (EG G)) (hu : U.action = EG.action G)
    (f g : C(X,BG G)) (a : PrincipalMap B U f) (b : PrincipalMap B U g) :
    f.Homotopic g := by
  obtain ⟨H⟩ := API.equivariantJoinHomotopy G G id P B.action.act a.toFun b.toFun
    (fun p k => by rw [a.equivariant,hu]; rfl)
    (fun p k => by rw [b.equivariant,hu]; rfl)
  let k : C(I × P,BG G) := ⟨fun z => U.proj (H z),U.continuous_proj.comp H.continuous⟩
  have inv (t : I) (p : P) (r : G) : k (t,B.action.act p r) = k (t,p) := by
    have e : H (t,B.action.act p r) = (EG.action G).act (H (t,p)) r := H.prop' t p r
    change U.proj (H _) = U.proj (H _)
    have act (q : EG G) : U.proj ((EG.action G).act q r) = U.proj q := by
      rw [← hu,U.proj_act]
    rw [e,act]
  obtain ⟨l,hl⟩ := descend B k inv
  refine ⟨⟨l,?_,?_⟩⟩
  · intro x
    obtain ⟨p,rfl⟩ := surj B x
    exact (hl 0 p).trans ((congrArg U.proj (H.apply_zero p)).trans (a.over_base p))
  · intro x
    obtain ⟨p,rfl⟩ := surj B x
    exact (hl 1 p).trans ((congrArg U.proj (H.apply_one p)).trans (b.over_base p))

theorem classification : classificationType.{u} := by
  intro G _ _ _ _ U hp hu num X _ _
  refine ⟨fun f => Change.pull U f num,?_,?_,?_⟩
  · intro f g
    refine ⟨pullHomotopic U num f g,?_⟩
    rintro ⟨e⟩
    refine uniqueBase (pullback U f f.continuous) U hu f g (Pull.principalProjection U f) ?_
    refine ⟨⟨fun z => (e.toHomeomorph z).val.2,
      (continuous_subtype_val.comp e.toHomeomorph.continuous).snd⟩,?_,?_⟩
    · intro z
      exact (e.toHomeomorph z).property.symm.trans (congrArg g (e.over_base z))
    · intro z r
      exact congrArg (fun w : PullbackTotal U g => w.val.2) (e.equivariant z r)
  · rintro P _ B ⟨ι,V,⟨_,_,part,hpart⟩,charts⟩
    choose d hd using charts
    obtain ⟨c,ρ,hρ⟩ := countableCharts B d part (by
      intro i
      change tsupport (part i) ⊆ (d i).baseSet
      rw [hd]
      exact hpart i)
    let a : C(P,EG G) := ⟨liftPoint B c ρ hρ,liftContinuous B c ρ hρ⟩
    have eq (p : P) (r : G) : a (B.action.act p r) = U.action.act (a p) r := by
      rw [hu]
      exact liftAct B c ρ hρ p r
    let k : C(Unit × P,BG G) := ⟨fun z => U.proj (a z.2),
      U.continuous_proj.comp (a.continuous.comp continuous_snd)⟩
    obtain ⟨l,hl⟩ := descend B k (by
      intro t p r
      change U.proj (a _) = U.proj (a _)
      rw [eq,U.proj_act])
    let f : C(X,BG G) := ⟨fun x => l ((),x),l.continuous.comp
      (continuous_const.prodMk continuous_id)⟩
    let b : C(P,PullbackTotal U f) := ⟨fun p => ⟨(B.proj p,a p),hl () p⟩,
      (B.continuous_proj.prodMk a.continuous).subtype_mk _⟩
    obtain ⟨e,he⟩ := Associated.iso B (pullback U f f.continuous)
      ⟨b,fun _ => rfl,fun p r => Subtype.ext (Prod.ext (B.proj_act _ _) (eq p r))⟩
    exact ⟨f,⟨a,fun p => (hl () p).symm,eq⟩,e,c,ρ,hρ,
      fun p => congrArg Subtype.val (he p),fun p i =>
        ⟨rfl,fun h => ⟨inside B c ρ hρ p i h,rfl⟩⟩⟩
  · intro Y _ _ f g
    exact ⟨(Pull.principalSuccessive U f g).choose⟩

theorem change : changeType.{u} := by
  intro G H X P _ _ _ _ _ _ U V hp hu hq hv φ B A f a
  let b := (EG.map φ).comp a.toFun
  obtain ⟨e,he⟩ := Change.identify B φ.toMonoidHom A V ((BG.map φ).comp f) b
    (by
      intro p
      change V.proj (EG.map φ (a.toFun p)) = BG.map φ (f (B.proj p))
      rw [← a.over_base,hp,hq]
      rfl)
    (by
      intro p r
      change EG.map φ (a.toFun _) = V.action.act (EG.map φ (a.toFun p)) (φ r)
      rw [a.equivariant,hu,hv,EG.map_act])
  refine ⟨e,fun p h => ?_⟩
  rw [he,hv]
  rfl

end JointTopology.Bundles.Classification
