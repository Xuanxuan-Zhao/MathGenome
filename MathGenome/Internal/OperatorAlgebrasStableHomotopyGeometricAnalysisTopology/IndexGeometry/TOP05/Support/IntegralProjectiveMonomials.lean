import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.IntegralProjectiveMonomials
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveProducts
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs

noncomputable section
open CategoryTheory JointTopology JointTopology.Bundles Projective P202Specs.CupProduct
open ProjectiveProducts ProjectiveRingSpec
namespace IndexGeometry.TOP05.IntegralProjectiveMonomials
open FinitePowersSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false

private lemma prod_add {M : Type*} [Monoid M] {r : ℕ} (x : Fin r → M)
    (a d : Exp r) (hc : ∀ i j, Commute (x i) (x j)) :
    (List.ofFn fun i => x i ^ a i).prod * (List.ofFn fun i => x i ^ d i).prod =
    (List.ofFn fun i => x i ^ (a i + d i)).prod := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := fun i => x i ^ d i),
      List.ofFn_succ (f := fun i => x i ^ (a i + d i))]
    simp only [List.prod_cons]
    have comm : Commute (List.ofFn fun i : Fin r => x i.succ ^ a i.succ).prod
        (x 0 ^ d 0) := by
      apply Commute.list_prod_left
      intro y hy
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
      exact ((hc _ _).pow_left _).pow_right _
    rw [pow_add, mul_assoc, ← mul_assoc _ (x 0 ^ d 0), comm.eq, mul_assoc,
        ← mul_assoc (x 0 ^ a 0)]
    rw [ih (fun i => x i.succ) (fun i => a i.succ) (fun i => d i.succ)
      (fun i j => hc _ _)]

variable {U V : TopCat.{0}} {r : ℕ}
    (μ : NaturalCohomologyRing.{0,0} ℤ) (v : H ℤ (infinite ℂ) 2)

private abbrev coord (c : Tuple U r) (i : Fin r) : HStar ℤ U :=
  DirectSum.of (H ℤ U) 2 (hPullback ℤ (TopCat.ofHom (c i)) 2 v)

private def tupleMap (c : Tuple U r) : U ⟶ power (infinite ℂ) r :=
  TopCat.ofHom ⟨fun z i => c i z, continuous_pi fun i => (c i).continuous⟩

private lemma pull_prod (f : V ⟶ U) (x : Fin r → HStar ℤ U) (c : Tuple V r)
    (he : ∀ i, μ.pullback f (x i) = coord v c i) (a : Exp r) :
    letI := (μ.ring U).gradedRing
    letI := (μ.ring V).gradedRing
    μ.pullback f (List.ofFn fun i => x i ^ a i).prod =
      (List.ofFn fun i => coord v c i ^ a i).prod := by
  letI := (μ.ring U).gradedRing
  letI := (μ.ring V).gradedRing
  letI := (μ.ring U).algebra
  letI := (μ.ring V).algebra
  rw [map_list_prod,List.map_ofFn]
  congr 2
  funext i
  rw [Function.comp_apply,map_pow,he]

private lemma tuple_coord (c : Tuple U r) (i : Fin r) :
    μ.pullback (tupleMap c) (DirectSum.of _ 2 (hPullback ℤ (proj (infinite ℂ) i) 2 v)) =
    coord v c i := by
  rw [μ.pullback_homogeneous, LerayHirsch.compH]
  rfl

private lemma deg (a : Exp r) (s : ℕ) :
    weight a = (s : ℤ) ↔ ∑ i, 2 * a i = s := by
  rw [← Finset.mul_sum, ← Nat.cast_inj (R := ℤ)]
  simp [weight]

private lemma homogeneous (hv : Products μ v) (c : Tuple U r) (a : Exp r)
    (s : ℕ) (h : weight a = (s : ℤ)) :
    letI := (μ.ring U).gradedRing
    ∃ z : H ℤ U s, DirectSum.of _ s z = (List.ofFn fun i => coord v c i ^ a i).prod := by
  letI := (μ.ring U).gradedRing
  obtain ⟨B,hB⟩ := (hv r).1.2.2 s
  let j : Exponents r 2 s (fun _ => True) := ⟨a,fun _ => trivial,(deg a s).mp h⟩
  refine ⟨hPullback ℤ (tupleMap c) s (B j), ?_⟩
  rw [← μ.pullback_homogeneous, hB]
  exact pull_prod μ v _ _ c (tuple_coord μ v c) a

private lemma coord_natural (f : V ⟶ U) (c : Tuple U r) (b : Tuple V r)
    (h : ∀ i, ((c i).comp f.hom).Homotopic (b i)) (i : Fin r) :
    μ.pullback f (coord v c i) = coord v b i := by
  unfold coord
  rw [μ.pullback_homogeneous, LerayHirsch.compH]
  have Hf : TopCat.Homotopy (f ≫ TopCat.ofHom (c i)) (TopCat.ofHom (b i)) :=
    Classical.choice (h i)
  exact congrArg _ (ConcreteCategory.congr_hom
    ((P202.CohomologyPairs.homotopy_invariant ℤ ℤ).1 Hf (2 : ℕ)) v)

private lemma fold_prod (hv : Products μ v) (b : Tuple V r) (a d : Exp r) :
    letI := (μ.ring V).gradedRing
    (List.ofFn fun i => coord v (Fin.append b b) i ^ Fin.append a d i).prod =
      (List.ofFn fun i => coord v b i ^ (a+d) i).prod := by
  letI := (μ.ring V).gradedRing
  letI := (μ.ring V).algebra
  letI := (μ.ring (power (infinite ℂ) r)).gradedRing
  letI := (μ.ring (power (infinite ℂ) r)).algebra
  have hc (i j : Fin r) : Commute (coord v b i) (coord v b j) := by
    rw [← tuple_coord μ v b i, ← tuple_coord μ v b j]
    exact ((hv r).1.1 i j).map _
  rw [List.ofFn_add, List.prod_append]
  simp only [coord, Fin.append_left', Fin.append_right]
  exact prod_add (coord v b) a d hc

private lemma coord_zero (hv : Products μ v) (c : Tuple U r) (i : Fin r)
    (m k : ℕ) (h : m < k) (g : C(U, Lines ℂ m))
    (hg : c i = (ComplexProjectiveSpec.stage m).comp g) :
    letI := (μ.ring U).gradedRing
    coord v c i ^ k = 0 := by
  let Y := power (X ℂ m) 1
  let f : U ⟶ Y := TopCat.ofHom ⟨fun z _ => g z, continuous_pi fun _ => g.continuous⟩
  letI := (μ.ring U).gradedRing
  letI := (μ.ring U).algebra
  letI := (μ.ring Y).gradedRing
  letI := (μ.ring Y).algebra
  have hz := congrArg (μ.pullback f) ((hv 1).2 m |>.2.1 0 k (Nat.not_le.mpr h))
  rw [map_pow,map_zero,μ.pullback_homogeneous,LerayHirsch.compH,LerayHirsch.compH] at hz
  unfold coord
  rw [hg]
  exact hz

theorem exists_data : Nonempty Data := by
  obtain ⟨μ⟩ := P202.CupProduct.cohomologyRing.{0,0} ℤ
  obtain ⟨v,_,_,_,hv⟩ := ProjectiveProducts.complex ℤ μ
  let mon {U : TopCat.{0}} {r : ℕ} (c : Tuple U r) (a : Exp r) (s : ℕ)
      (h : weight a = (s : ℤ)) := (homogeneous μ v hv c a s h).choose
  have formula {U : TopCat.{0}} {r : ℕ} (c : Tuple U r) (a : Exp r) (s : ℕ)
      (h : weight a = (s : ℤ)) := (homogeneous μ v hv c a s h).choose_spec
  have nat {U V : TopCat.{0}} {r : ℕ} (f : V ⟶ U) (c : Tuple U r) (b : Tuple V r)
      (he : ∀ i, ((c i).comp f.hom).Homotopic (b i)) (a : Exp r) s h :
      hPullback ℤ f s (mon c a s h) = mon b a s h := by
    apply DirectSum.of_injective (β := H ℤ V) s
    rw [← μ.pullback_homogeneous]
    unfold mon
    rw [formula c a s h, formula b a s h]
    exact pull_prod μ v f _ b (coord_natural μ v f c b he) a
  refine ⟨⟨μ,v,@mon,@formula,@nat,?_,?_,?_⟩⟩
  · intro U V r f c b he a d s h k
    rw [nat f c _ he _ s h]
    apply DirectSum.of_injective (β := H ℤ V) s
    unfold mon
    rw [formula _ _ s h, formula b _ s k]
    exact fold_prod μ v hv b a d
  · intro U r c a s h i m hi g hg
    apply DirectSum.of_injective (β := H ℤ U) s
    unfold mon
    rw [formula c a s h, map_zero]
    letI := (μ.ring U).gradedRing
    exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, coord_zero μ v hv c i m _ hi g hg⟩)
  · intro U r N c e he s
    let Y := power (X ℂ N) r
    let f : U ≅ Y := TopCat.isoOfHomeo e
    have bij : Function.Bijective (hPullback ℤ f.hom s) :=
      ConcreteCategory.bijective_of_isIso ((P202Specs.CohomologyPairs.ordinaryCohomologyFunctor ℤ ℤ (s : ℤ)).map f.hom.op)
    let L := LinearEquiv.ofBijective _ bij
    obtain ⟨B,hB⟩ := ((hv r).2 N).2.2 s
    apply top_unique
    rw [← (B.map L).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    refine ⟨j.val,(deg _ _).mpr j.property.2,j.property.1,?_⟩
    rw [Module.Basis.map_apply]
    change hPullback ℤ f.hom s (B j) = _
    apply DirectSum.of_injective (β := H ℤ U) s
    unfold mon
    rw [← μ.pullback_homogeneous, hB, formula c j.val s ((deg _ _).mpr j.property.2)]
    apply pull_prod μ v
    intro i
    rw [μ.pullback_homogeneous,LerayHirsch.compH,LerayHirsch.compH]
    have eq : (f.hom ≫ proj (X ℂ N) i) ≫ stage ℂ N = TopCat.ofHom (c i) :=
      TopCat.hom_ext (ContinuousMap.ext fun z => (he i z).symm)
    rw [eq]

end IndexGeometry.TOP05.IntegralProjectiveMonomials
