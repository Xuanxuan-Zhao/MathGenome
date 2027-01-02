import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottAddition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableUnitary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_5

noncomputable section
namespace IndexGeometry.TOP05.BottAddition
open BottSpaceSpec ThomTowerSpec ThomTowerSpec.Bott StableUnitarySpec StableGrass
open BundleKSpec (K0 evaluation)
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {B : BU} {a : K0 X} {f g : C(X,B.Space)}

private lemma pointwiseZero (hf : Classifies B a f) : a ∈ vanishing X := by
  intro x q hq
  have hz : evaluation ℂ x a = 0 := (eval_zero x a).mpr (rank_rep hf x).symm
  rw [(BundleGroup.pull _).unique hq (Products.pb_of _)]
  exact BottProduct.constantZero x a hz

private lemma compareMaps (hf : Classifies B a f) (hg : Classifies B a g) :
    f.Homotopic g := by
  have h := ((StableGrass.classification B.stages).2.2.1 a a _ _ hf hg).mp rfl
  exact (ContinuousMap.Homotopic.refl (ContinuousMap.snd : C(StableGrass.Target B.tower,B.Space))).comp h

private lemma transport (h : f.Homotopic g) (hg : Classifies B a g) :
    Classifies B a f := by
  obtain ⟨E,s,e,N,j,l,hl,hom⟩ := hg
  let i : C(B.Space,StableGrass.Target B.tower) :=
    ⟨fun z => (0,z),continuous_const.prodMk continuous_id⟩
  exact ⟨E,s,e,N,j,l,hl,((ContinuousMap.Homotopic.refl i).comp h).trans hom⟩

/-- Both representatives may be enlarged without changing either index. -/
private lemma commonStage (x : X) (e : Comparison)
    (he : ∀ u : Family x, ∀ c, SUIndex u.map c ↔ (e x (cls u)).val = c)
    {b : K0 X} (ha : a ∈ vanishing X) (hb : b ∈ vanishing X) :
    ∃ k, ∃ u v : C(X,Loops k), SUIndex u a ∧ SUIndex v b := by
  obtain ⟨p,hp⟩ := (e x).surjective ⟨a,ha⟩
  obtain ⟨q,hq⟩ := (e x).surjective ⟨b,hb⟩
  obtain ⟨u,rfl⟩ := Quot.exists_rep p
  obtain ⟨v,rfl⟩ := Quot.exists_rep q
  have pad (w : Family x) (m : ℕ) :
      SUIndex (StableUnitary.padded w m).map (e x (cls w)).val :=
    (he _ _).mpr (congrArg (fun t => (e x t).val) (StableUnitary.cls_pad w m).symm)
  have hu := pad u v.k
  have hv := pad v u.k
  change e x (cls u) = _ at hp
  change e x (cls v) = _ at hq
  rw [hp] at hu
  rw [hq] at hv
  obtain ⟨k,_,l,r,_,_,hl,hr⟩ := StableUnitary.sameSize
    (StableUnitary.padded u v.k) (StableUnitary.padded v u.k) (Nat.add_comm _ _)
  rw [hl] at hu
  rw [hr] at hv
  exact ⟨k,l,r,hu,hv⟩

theorem addition : BottAdditionSpec.addition := by
  intro one col fib lift c n d B F sum mul pointwise H product X _ _ _ f g a b hf hg
  change Classifies B (a+b) (sum.comp (f.prodMk g))
  cases isEmpty_or_nonempty X with
  | inl empty =>
    obtain ⟨l,hl⟩ := (StableGrass.classification B.stages).1 (a+b)
    have eq : liftMap B (sum.comp (f.prodMk g)) = l :=
      ContinuousMap.ext fun x => isEmptyElim x
    unfold Classifies
    rwa [eq]
  | inr inhabited =>
    obtain ⟨x⟩ := inhabited
    obtain ⟨e,he⟩ := StableUnitary.stableClassification one col fib lift c n d
    obtain ⟨k,u,v,hu,hv⟩ := commonStage x e (fun w => (he x w).1)
      (pointwiseZero hf) (pointwiseZero hg)
    have h₁ := compareMaps hf ((F.positive k u a).mp hu)
    have h₂ := compareMaps hg ((F.positive k v b).mp hv)
    let w := (mul k).comp (u.prodMk v)
    have hw := SUFamilies.mulIndex d hu hv w (fun y => pointwise k (u y) (v y))
    refine transport (((ContinuousMap.Homotopic.refl sum).comp
      (h₁.prodMk h₂)).trans ?_) ((F.positive k w _).mp hw)
    exact ⟨⟨⟨fun p => H k (p.1,u p.2,v p.2), (H k).continuous.comp
      (continuous_fst.prodMk ((u.continuous.comp continuous_snd).prodMk
        (v.continuous.comp continuous_snd)))⟩,
      fun y => (product k (u y) (v y)).1, fun y => (product k (u y) (v y)).2⟩⟩

end IndexGeometry.TOP05.BottAddition
