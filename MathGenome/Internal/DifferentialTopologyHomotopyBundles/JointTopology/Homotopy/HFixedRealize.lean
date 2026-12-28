import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFixedRealize
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRealize
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_23
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_21
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory P202.Cellular Convexity Opposite JointTopology.Realization Topology
open scoped Simplicial
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial
open HCG
open private rep rep_eq rep_base from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_20
variable {G : Type u} [Group G] (X : GSSet G)

@[instance_reducible] private def topAct : MulAction G |X.V| where
  smul g z := SSet.toTop.map (X.ρ g).asHom z
  one_smul z := by change SSet.toTop.map (X.ρ 1).asHom z = z; rw [map_one, End.one_asHom, SSet.toTop.map_id]; rfl
  mul_smul g h z := by change SSet.toTop.map (X.ρ (g*h)).asHom z = _; rw [map_mul, End.mul_asHom, Functor.map_comp]; rfl

@[instance_reducible] private def ndAct (n : ℕ) : MulAction G (X.V.nonDegenerate n) where
  smul g x := SSet.nonDegenerateEquivOfIso (X.ρAut g).asIso x
  one_smul x := by
    apply Subtype.ext
    change (X.ρ 1).asHom.app _ x.val = x.val
    rw [map_one]; rfl
  mul_smul g h x := by
    apply Subtype.ext
    change (X.ρ (g*h)).asHom.app _ x.val = _
    rw [map_mul]; rfl

private lemma orbitLabels (G Y : Type u) [Group G] [MulAction G Y] :
    ∃ (I : Type u) (H : I → Subgroup G) (l : (Σ i, Coset (H i)) ≃ Y),
      ∀ i q (g : G), l ⟨i,g • q⟩ = g • l ⟨i,q⟩ := by
  let I := Quotient (MulAction.orbitRel G Y)
  let H : I → Subgroup G := fun i => MulAction.stabilizer G i.out
  let l : (Σ i, Coset (H i)) ≃ Y := (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G Y).symm
  refine ⟨I,H,l,?_⟩
  intro i q g
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective (show G ⧸ H i from q)
  exact mul_smul g a i.out


private lemma generated (Y : SSet.{u}) : CompactlyGeneratedSpace |Y| := by
  obtain ⟨_,_,h⟩ := cwTheorem.{u}
  obtain ⟨C,_⟩ := h Y
  apply uCompactlyGeneratedSpace_of_isClosed
  intro s hs
  apply (CWStructure.weak_topology s).mpr
  intro n c
  let S := CompHaus.of (ULift.{u} (Disk n))
  let f : C(S, |Y|) := (characteristic |Y| n c).comp ⟨ULift.down,Homeomorph.ulift.continuous⟩
  exact (hs S f).preimage Homeomorph.ulift.symm.continuous

private def toKHomeo {Y Z : Type u} [t : TopologicalSpace Y] [TopologicalSpace Z]
    [CompactlyGeneratedSpace Y] (e : Y ≃ₜ Z) : Y ≃ₜ K Z where
  toEquiv := e.toEquiv.trans forgetK.symm
  continuous_toFun := by
    have h : Continuous (forgetK (X := Y)).symm := by
      change @Continuous Y Y t (TopologicalSpace.compactlyGenerated.{u} Y) id
      rw [← eq_compactlyGenerated]
      exact continuous_id
    exact (kMap (A := Y) (B := Z) ⟨e,e.continuous⟩).continuous.comp h
  continuous_invFun := e.symm.continuous.comp
    (continuous_from_compactlyGenerated.{u} (X := Z) (forgetK (X := Z)) (fun _ g => g.continuous))

private lemma base_iff (H : Subgroup G) (g : G) :
    g • base H = base H ↔ g ∈ H := by
  change (QuotientGroup.mk (g*1) : G ⧸ H) = QuotientGroup.mk 1 ↔ _
  rw [QuotientGroup.eq]
  simp

private lemma injectiveBase (A : Orbit G) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((atBase X A).app n) := by
  intro x y h
  apply Subtype.ext
  funext q
  have hq (f : Spec.OrbitMaps X A n) :
      f.val q = (X.ρ (rep A.subgroup q)).asHom.app n ((atBase X A).app n f) :=
    (congrArg f.val (rep_base A.subgroup q).symm).trans (f.property _ _)
  rw [hq x,hq y,h]

private lemma fixedLift (A : Orbit G) (n : SimplexCategoryᵒᵖ) (x : X.V.obj n)
    (hx : ∀ g : G, g ∈ A.subgroup → (X.ρ g).asHom.app n x = x) :
    ∃ f : Spec.OrbitMaps X A n, f.val (base A.subgroup) = x := by
  let T (a : G) := (X.ρ a).asHom.app n x
  have eq (a b : G) (h : (QuotientGroup.mk a : G ⧸ A.subgroup) = QuotientGroup.mk b) :
      T a = T b := by
    calc
      T a = (X.ρ a).asHom.app n ((X.ρ (a⁻¹*b)).asHom.app n x) := by
        rw [hx _ (QuotientGroup.eq.mp h)]
      _ = T (a * (a⁻¹*b)) := by unfold T; rw [map_mul X.ρ a]; rfl
      _ = T b := by rw [mul_inv_cancel_left]
  refine ⟨⟨fun q => T (rep A.subgroup q),?_⟩,?_⟩
  · intro g q
    change T _ = _
    rw [eq _ (g * rep A.subgroup q) (by
      rw [rep_eq]
      exact congrArg (fun z : Coset A.subgroup => g • z) (rep_eq A.subgroup q).symm)]
    unfold T
    rw [map_mul]; rfl
  · exact (eq _ 1 (rep_eq A.subgroup (base A.subgroup))).trans (by unfold T; rw [map_one]; rfl)

private lemma fixedHomeo (A : Orbit G) :
    letI := topAct X
    ∃ e : |Spec.fixedSet X A| ≃ₜ Equivariant.Spec.fixed |X.V| A.subgroup,
      ∀ z, (forgetK (e z)).val = SSet.toTop.map (atBase X A) z := by
  let := topAct X
  let f := atBase X A
  have : ∀ n, Mono (f.app n) := fun n =>
    (CategoryTheory.mono_iff_injective _).mpr (injectiveBase X A n)
  have : Mono f := NatTrans.mono_of_mono_app f
  let R := SSet.Subcomplex.range f
  let j := SSet.Subcomplex.toRange f
  let b := TopCat.homeoOfIso (SSet.toTop.mapIso (asIso j))
  let F : Set |X.V| := {z | ∀ g : G, g ∈ A.subgroup → g • z = z}
  have hr : Set.range (SSet.toTop.map R.ι) = F := by
    ext z
    obtain ⟨⟨n,x,t⟩,rfl⟩ := (interiorTheorem X.V).2 z
    rw [selected,coord_eval]
    change (∃ y : Spec.OrbitMaps X A (op ⦋n⦌), y.val (base A.subgroup) = x.val) ↔ _
    constructor
    · rintro ⟨y,hy⟩ g hg
      change SSet.toTop.map (X.ρ g).asHom (chart X.V n x.val t.val) = chart X.V n x.val t.val
      rw [chart_natural,← hy,← y.property,(base_iff _ _).mpr hg]
    · intro hz
      apply fixedLift
      intro g hg
      let y := SSet.nonDegenerateEquivOfIso (X.ρAut g).asIso x
      have he : evaluate X.V ⟨n,y,t⟩ = evaluate X.V ⟨n,x,t⟩ :=
        (chart_natural (X.ρ g).asHom n x.val t.val).symm.trans (hz g hg)
      have hy : y = x := congrArg Prod.fst (Sigma.mk.inj ((interiorTheorem X.V).1 he)).2.eq
      exact congrArg Subtype.val hy
  let e := b.trans ((inclusion_closed R).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr))
  have := generated (Spec.fixedSet X A)
  refine ⟨toKHomeo e,fun z => ?_⟩
  change SSet.toTop.map R.ι (SSet.toTop.map j z) = SSet.toTop.map f z
  exact ConcreteCategory.congr_hom (SSet.toTop.map_comp j R.ι).symm z

set_option maxHeartbeats 800000 in
theorem fixedRealization : realizationSpec.{u} := by
  intro G _ _ X
  let act := topAct X
  refine ⟨act,fun _ _ => rfl,⟨fun g => (SSet.toTop.map (X.ρ g).asHom).hom.continuous⟩,
    generated X.V,?_,?_⟩
  · obtain ⟨d,hd,h⟩ := cwTheorem.{u}
    obtain ⟨C,idx,hc,_⟩ := h X.V
    let acts : ∀ n, MulAction G (X.V.nonDegenerate n) := ndAct X
    choose I H l hl using fun n => @orbitLabels G (X.V.nonDegenerate n) _ (acts n)
    let label (n : ℕ) := (l n).trans (idx n).symm
    have lab (n : ℕ) (i : I n) (q : Coset (H n i)) (g : G) :
        (idx n (label n ⟨i,g • q⟩)).val =
          (X.ρ g).asHom.app _ (idx n (label n ⟨i,q⟩)).val := by
      simp only [label,Equiv.trans_apply,Equiv.apply_symm_apply,hl]
      rfl
    let O : CellOrbits G |X.V| := {
      Index := I
      stabilizer := H
      label := label
      action := by
        intro n i q g t
        rw [hc,hc,lab]
        exact (chart_natural (X.ρ g).asHom n _ _).symm }
    refine ⟨C,O,idx,d,hd,hc,lab,?_⟩
    intro n i g
    dsimp only
    rw [← lab]
    constructor
    · intro hg
      rw [(base_iff _ _).mpr hg]
    · intro he
      have eq := (label n).injective ((idx n).injective (Subtype.ext he))
      exact (base_iff _ _).mp (Sigma.mk.inj eq).2.eq
  · choose e he using fixedHomeo X
    refine ⟨e,he,?_⟩
    intro A B a g hg z
    let m : Spec.fixedSet X B ⟶ Spec.fixedSet X A := (Spec.fixedDiagram X).map a.op
    change |Spec.fixedSet X B| at z
    refine (he A (SSet.toTop.map m z)).trans (Eq.trans ?_ (congrArg (fun y : |X.V| => g • y) (he B z).symm))
    obtain ⟨⟨n,x,t⟩,rfl⟩ := (interiorTheorem (Spec.fixedSet X B)).2 z
    change SSet.toTop.map (atBase X A) (SSet.toTop.map m
        (chart (Spec.fixedSet X B) n x.val t.val)) =
      SSet.toTop.map (X.ρ g).asHom (SSet.toTop.map (atBase X B)
        (chart (Spec.fixedSet X B) n x.val t.val))
    rw [chart_natural,chart_natural,chart_natural,chart_natural]
    exact congrArg (fun y => chart X.V n y t.val)
      ((congrArg x.val.val hg.symm).trans (x.val.property g _))

end JointTopology.Homotopy.Equivariant.Simplicial
