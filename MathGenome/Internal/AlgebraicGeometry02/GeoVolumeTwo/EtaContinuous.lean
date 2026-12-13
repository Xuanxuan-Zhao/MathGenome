import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaContinuous
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
namespace GeoVolumeTwo.EtaContinuous
open GaloisFormalization.GH.Model
open GaloisFormalization
universe u v w
set_option backward.isDefEq.respectTransparency false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

theorem exactRows : Specs.exactRows.{u,v} := by
  intro G _ _ _ A B C S
  exact ⟨fun n => ⟨S.cochainI_injective n, S.cochain_exact n, S.cochainP_surjective n⟩,
    GH.continuousCohomology_longExact S⟩

private theorem classEq {n : ℕ} (a b : continuousCocycles G M n) :
    continuousClass G M n a = continuousClass G M n b ↔
      ∃ t : continuousCochains G M n.pred, continuousIncoming G M n t = a.val - b.val := by
  rw [GH.continuousClass_eq_iff]
  change (∃ t, _ = a - b) ↔ _
  exact ⟨fun ⟨t, ht⟩ => ⟨t, congrArg Subtype.val ht⟩,
    fun ⟨t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩

namespace Layer
variable (L : Layer G M)
omit [IsTopologicalGroup G] [ContinuousSMul G M] in
theorem injective (n : ℕ) : Function.Injective (L.co n) := by
  intro a b h
  apply Subtype.ext
  funext x
  choose y hy using fun j => L.surj (x j)
  have e := L.inj (show L.i (a.val (fun j => L.π (y j))) = L.i (b.val (fun j => L.π (y j))) from
    congrArg (fun z : continuousCochains G M n => z.val y) h)
  rwa [show (fun j => L.π (y j)) = x from funext hy] at e

theorem liftCycle {n : ℕ} (c : continuousCocycles G M n)
    (h : c.val ∈ LinearMap.range (L.co n)) :
    ∃ b, L.cy n b = c := by
  obtain ⟨t, ht⟩ := h
  have hd : continuousDifferential L.Q L.A.obj n t = 0 := by
    apply L.injective (n+1)
    rw [co, continuousCochainMap_d _ _ _ L.eqv, ← co, ht, LinearMap.mem_ker.mp c.property, map_zero]
  exact ⟨⟨t, LinearMap.mem_ker.mpr hd⟩, Subtype.ext ht⟩

theorem incoming (n : ℕ) (t : continuousCochains L.Q L.A.obj n.pred) :
    L.co n (continuousIncoming L.Q L.A.obj n t) = continuousIncoming G M n (L.co n.pred t) := by
  cases n with
  | zero => exact map_zero _
  | succ n => exact continuousCochainMap_d _ _ _ L.eqv _ _
/-- Restriction through the image subgroup works for coefficient inclusions
as well as for inflation from finite quotients. -/
theorem restrict_commutes (D : Subgroup G) (n : ℕ) (x : ContinuousH L.Q L.A.obj n) :
    continuousRestriction G M D n (L.H n x) =
      (L.restrict D).H n (continuousRestriction L.Q L.A.obj (L.π.comp D.subtype).range n x) := by
  obtain ⟨c,rfl⟩ := GH.continuousClass_surjective n x
  rfl
end Layer

theorem comparisonOfCochains {ι : Type w} (L : ι → Layer G M) (r : ι → ι → Prop)
    (trans : ∀ {i j k}, r i j → r j k → r i k)
    (mono : ∀ n i j, r i j → LinearMap.range ((L i).co n) ≤ LinearMap.range ((L j).co n))
    (lift : ∀ n i (c : continuousCochains G M n), ∃ j, r i j ∧ c ∈ LinearMap.range ((L j).co n)) :
    Comparison L r := by
  intro n
  refine ⟨fun i => (L i).injective n, mono n, lift n, ?_, ?_⟩
  · intro i x
    obtain ⟨c, rfl⟩ := GH.continuousClass_surjective n x
    obtain ⟨j,hj,hc⟩ := lift n i c.val
    obtain ⟨b,rfl⟩ := (L j).liftCycle c hc
    exact ⟨j,hj,continuousClass (L j).Q (L j).A.obj n b,rfl⟩
  · intro i a b
    constructor
    · intro h
      obtain ⟨t,ht⟩ := (classEq a b).mp h
      obtain ⟨j,hj,ha⟩ := lift n i a.val
      obtain ⟨k,hk,hb⟩ := lift n j b.val
      obtain ⟨l,hl,s,hs⟩ := lift n.pred k t
      obtain ⟨c,hc⟩ := (L l).liftCycle a (mono n j l (trans hk hl) ha)
      obtain ⟨d,hd⟩ := (L l).liftCycle b (mono n k l hl hb)
      refine ⟨l,trans hj (trans hk hl),c,d,hc,hd,(classEq c d).mpr ⟨s,?_⟩⟩
      apply (L l).injective n
      rw [Layer.incoming, hs, ht, map_sub]
      exact congrArg₂ (· - ·) (congrArg Subtype.val hc.symm) (congrArg Subtype.val hd.symm)
    · rintro ⟨j,_,c,d,rfl,rfl,h⟩
      exact congrArg ((L j).H n) h


section
variable [CompactSpace G]

omit [ContinuousSMul G M] [CompactSpace G] in
private theorem partRange (P : Part G M) (n : ℕ) (c : continuousCochains G M n) :
    c ∈ LinearMap.range (P.layer.co n) ↔ Set.range c.val ⊆ Set.range P.i := by
  constructor
  · rintro ⟨d,rfl⟩ _ ⟨x,rfl⟩
    exact ⟨d.val x,rfl⟩
  · intro h
    let s := Function.invFun P.i
    have e : ∀ x, P.i (s (c.val x)) = c.val x := by
      intro x
      exact Function.invFun_eq (h (Set.mem_range_self x))
    exact ⟨⟨s ∘ c.val, (continuous_of_discreteTopology (f := s)).comp c.property⟩,
      Subtype.ext (funext e)⟩

theorem unionComparison : Specs.unionComparison.{u,v,w} := by
  intro G _ _ _ _ _ _ M _ _ _ _ _ ι _ P hd hu
  refine comparisonOfCochains _ _ ?_ ?_ ?_
  · exact fun h k => Set.Subset.trans h k
  · intro n i j hij c hc
    exact (partRange _ _ _).mpr (((partRange _ _ _).mp hc).trans hij)
  · intro n i c
    obtain ⟨k,hk⟩ := (isCompact_range (show Continuous c.val from c.property)).elim_directed_cover
      (fun j => Set.range (P j).i) (fun _ => isOpen_discrete _)
      (fun m _ => Set.mem_iUnion.mpr (hu m)) hd
    obtain ⟨j,hij,hkj⟩ := hd i k
    exact ⟨j,hij,(partRange _ _ _).mpr (hk.trans hkj)⟩
end

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
private theorem layerRange (L : Layer G M) [DiscreteTopology L.Q] (n : ℕ)
    (c : continuousCochains G M n) :
    c ∈ LinearMap.range (L.co n) ↔ Set.range c.val ⊆ Set.range L.i ∧
      ∀ x y : Fin n → G, (∀ k, L.π (x k) = L.π (y k)) → c.val x = c.val y := by
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨by rintro _ ⟨x,rfl⟩; exact ⟨d.val (fun k => L.π (x k)),rfl⟩,
      fun x y h => congrArg L.i (congrArg d.val (funext h))⟩
  · rintro ⟨hi,hπ⟩
    choose s hs using L.surj
    choose a ha using fun x => hi (Set.mem_range_self (f := c.val) x)
    refine ⟨⟨fun y => a (s ∘ y), continuous_of_discreteTopology⟩,Subtype.ext (funext fun x => ?_)⟩
    exact (ha _).trans (hπ _ _ fun k => hs _)

private theorem discreteComparison {ι : Type w} [SemilatticeInf ι] [Nonempty ι]
    [CompactSpace G] (L : ι → Layer G M) [∀ i, DiscreteTopology (L i).Q]
    (inc : ∀ i j : ι, j ≤ i → Set.range (L i).i ⊆ Set.range (L j).i)
    (cover : ∀ m, ∃ i, m ∈ Set.range (L i).i)
    (refineπ : ∀ i j : ι, j ≤ i → ∀ x y, (L j).π x = (L j).π y → (L i).π x = (L i).π y)
    (sep : ∀ x y : G, x ≠ y → ∃ i, (L i).π x ≠ (L i).π y) :
    Comparison L (· ≥ ·) := by
  refine comparisonOfCochains L (· ≥ ·) (fun h k => le_trans k h) ?_ ?_
  · intro n i j hij c hc
    obtain ⟨h,e⟩ := (layerRange _ _ _).mp hc
    exact (layerRange _ _ _).mpr ⟨h.trans (inc i j hij),
      fun x y he => e x y fun k => refineπ i j hij _ _ (he k)⟩
  · intro n i c
    have hc : Continuous c.val := c.property
    obtain ⟨j,hj⟩ := (isCompact_range hc).elim_directed_cover
      (fun j => Set.range (L j).i) (fun _ => isOpen_discrete _)
      (fun m _ => Set.mem_iUnion.mpr (cover m))
      (fun a b => ⟨a ⊓ b,inc _ _ inf_le_left,inc _ _ inf_le_right⟩)
    let X := Fin n → G
    let bad : Set (X × X) := {p | c.val p.1 ≠ c.val p.2}
    let U (k : ι) : Set (X × X) := {p | ∃ t, (L k).π (p.1 t) ≠ (L k).π (p.2 t)}
    have hb : IsCompact bad :=
      ((isClosed_discrete {p : M × M | p.1 ≠ p.2}).preimage
        ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))).isCompact
    have ho (k : ι) : IsOpen (U k) := by
      simp only [U, Set.ofPred_exists]
      exact isOpen_iUnion fun t => isOpen_ne_fun
        ((L k).cont.comp ((continuous_apply t).comp continuous_fst))
        ((L k).cont.comp ((continuous_apply t).comp continuous_snd))
    have hu : bad ⊆ ⋃ k, U k := by
      intro p hp
      obtain ⟨t,ht⟩ := Function.ne_iff.mp (show p.1 ≠ p.2 from fun h => hp (congrArg c.val h))
      obtain ⟨k,hk⟩ := sep _ _ ht
      exact Set.mem_iUnion.mpr ⟨k,t,hk⟩
    have hm (a b : ι) (h : b ≤ a) : U a ⊆ U b := by
      rintro p ⟨t,ht⟩
      exact ⟨t,fun e => ht (refineπ a b h _ _ e)⟩
    obtain ⟨k,hk⟩ := hb.elim_directed_cover U ho hu
      (fun a b => ⟨a ⊓ b,hm _ _ inf_le_left,hm _ _ inf_le_right⟩)
    refine ⟨i ⊓ (j ⊓ k),inf_le_left,(layerRange _ _ _).mpr
      ⟨hj.trans (inc _ _ (inf_le_right.trans inf_le_left)),?_⟩⟩
    intro x y he
    by_contra h
    obtain ⟨t,ht⟩ := hk (show (x,y) ∈ bad from h)
    exact ht (refineπ k _ (inf_le_right.trans inf_le_right) _ _ (he t))

theorem finiteComparison : Specs.finiteComparison.{u,v} := by
  intro G _ _ _ _ _ _ M _ _ _ _ _
  have small := @ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one G _ _ _ _ _
  let : Nonempty (OpenNormalSubgroup G) := ⟨(small isOpen_univ (Set.mem_univ _)).choose⟩
  let dq (U : OpenNormalSubgroup G) : DiscreteTopology (G ⧸ U.toSubgroup) :=
    QuotientGroup.discreteTopology U.isOpen
  have inc (U V : OpenNormalSubgroup G) (h : V ≤ U) :
      Set.range (finiteLayer G M U).i ⊆ Set.range (finiteLayer G M V).i := by
    rintro _ ⟨a,rfl⟩
    change fixedCoefficients G M U.toSubgroup at a
    exact ⟨⟨a.val,(mem_fixedCoefficients _ _ _ _).mpr fun g hg =>
      (mem_fixedCoefficients _ _ _ _).mp a.property g (h hg)⟩,rfl⟩
  have cover (m : M) : ∃ U, m ∈ Set.range (finiteLayer G M U).i := by
    have hc : Continuous (fun g : G => g • m) := continuous_id.smul continuous_const
    obtain ⟨U,hU⟩ := small ((isOpen_discrete ({m} : Set M)).preimage hc) (one_smul G m)
    exact ⟨U,⟨m,(mem_fixedCoefficients _ _ _ _).mpr fun g hg => hU hg⟩,rfl⟩
  have refπ (U V : OpenNormalSubgroup G) (h : V ≤ U) (x y : G) :
      (finiteLayer G M V).π x = (finiteLayer G M V).π y →
      (finiteLayer G M U).π x = (finiteLayer G M U).π y :=
    fun he => (QuotientGroup.eq (s := U.toSubgroup)).mpr (h ((QuotientGroup.eq (s := V.toSubgroup)).mp he))
  have sep (x y : G) (h : x ≠ y) :
      ∃ U, (finiteLayer G M U).π x ≠ (finiteLayer G M U).π y := by
    obtain ⟨U,hU⟩ := small (isClosed_singleton (x := x⁻¹ * y)).isOpen_compl
      (show 1 ≠ x⁻¹ * y from fun e => h (inv_mul_eq_one.mp e.symm))
    exact ⟨U,fun e => hU ((QuotientGroup.eq (s := U.toSubgroup)).mp e) rfl⟩
  let (U : OpenNormalSubgroup G) : DiscreteTopology (finiteLayer G M U).Q := dq U
  refine ⟨fun U => Subgroup.quotient_finite_of_isOpen _ U.isOpen,
    discreteComparison _ inc cover refπ sep,?_⟩
  intro D hd
  let : CompactSpace D := isCompact_iff_compactSpace.mp hd.isCompact
  let (U : OpenNormalSubgroup G) : DiscreteTopology ((finiteLayer G M U).restrict D).Q :=
    inferInstanceAs (DiscreteTopology ((finiteLayer G M U).π.comp D.subtype).range)
  refine ⟨discreteComparison (fun U => (finiteLayer G M U).restrict D) inc cover ?_ ?_,?_⟩
  · intro U V h x y e
    exact Subtype.ext (refπ U V h x y (congrArg Subtype.val e))
  · intro x y h
    obtain ⟨U,hU⟩ := sep x y fun e => h (Subtype.ext e)
    exact ⟨U,fun he => hU (congrArg Subtype.val he)⟩
  · exact fun U n x => (finiteLayer G M U).restrict_commutes D n x

section Contraction
variable [CompactSpace G]

omit [Group G] [IsTopologicalGroup G] [AddCommGroup M] [DistribMulAction G M] [ContinuousSMul G M] in
private theorem continuousCoind {X : Type*} [TopologicalSpace X] (f : X → Coind G M)
    (hf : Continuous (fun p : X × G => ev G M (f p.1) p.2)) : Continuous f := by
  apply (IsLocallyConstant.iff_continuous _).mp
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro b
  let bad : Set (X × G) := {p | ev G M (f p.1) p.2 ≠ ev G M b p.2}
  have hb : IsClosed bad :=
    (isClosed_discrete {p : M × M | p.1 ≠ p.2}).preimage
      (hf.prodMk ((ev G M b).continuous.comp continuous_snd))
  have he : f ⁻¹' {b} = (Prod.fst '' bad)ᶜ := by
    ext x
    constructor
    · intro h
      change f x = b at h
      rintro ⟨⟨y,g⟩,hy,rfl⟩
      exact hy (congrArg (fun z => ev G M z g) h)
    · intro h
      exact ContinuousMap.ext fun g => by
        by_contra hn
        exact h ⟨(x,g),hn,rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace bad hb).isOpen_compl

instance coindContinuous : ContinuousSMul G (Coind G M) := by
  constructor
  apply continuous_prod_of_discrete_right.mpr
  intro f
  exact continuousCoind _ ((ev G M f).continuous.comp (continuous_snd.mul continuous_fst))

private def evalAt (g : G) : Coind G M →+ M where
  toFun f := ev G M f g
  map_zero' := rfl
  map_add' _ _ := rfl

private def prepend {n : ℕ} (g : G) (x : Fin n → G) : Fin (n+1) → G :=
  Fin.cons g x

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] in
private theorem contPrepend (n : ℕ) :
    Continuous (fun p : (Fin n → G) × G => prepend p.2 p.1) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_snd
  | succ i => exact (continuous_apply i).comp continuous_fst

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
private theorem faceZero {n : ℕ} (g : G) (x : Fin (n+1) → G) :
    Fin.contractNth 0 (· * ·) (prepend g x) =
      prepend (g * x 0) (fun i => x i.succ) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [Fin.contractNth,prepend]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
private theorem faceSucc {n : ℕ} (g : G) (x : Fin (n+1) → G) (j : Fin (n+1)) :
    Fin.contractNth j.succ (· * ·) (prepend g x) =
      prepend g (Fin.contractNth j (· * ·) x) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [Fin.contractNth,prepend]
  | succ i => simp [Fin.contractNth,prepend]

/-- In inhomogeneous coordinates the contracting operator evaluates
the cochain on (g,x₁,…,xₙ) at the identity, with g the function argument. -/
private def primitive {n : ℕ} (c : continuousCochains G (Coind G M) (n+1)) :
    continuousCochains G (Coind G M) n :=
  let f := fun (x : Fin n → G) (g : G) => evalAt (M := M) 1 (c.val (prepend g x))
  have hf : Continuous (fun p : (Fin n → G) × G => f p.1 p.2) :=
    (continuous_of_discreteTopology (f := evalAt (G := G) (M := M) 1)).comp
      ((show Continuous c.val from c.property).comp (contPrepend n))
  ⟨fun x => (⟨f x, hf.comp (continuous_const.prodMk continuous_id)⟩ : C(G,M)),
    continuousCoind _ hf⟩

omit [DistribMulAction G M] [ContinuousSMul G M] in
private theorem primitive_d {n : ℕ} (c : continuousCocycles G (Coind G M) (n+1)) :
    continuousDifferential G (Coind G M) n (primitive c.val) = c.val := by
  apply Subtype.ext
  funext x
  apply ContinuousMap.ext
  intro g
  let E := evalAt (G := G) (M := M) 1
  let F := evalAt (M := M) g
  have h := congrArg (fun z : continuousCochains G (Coind G M) (n+2) =>
    E (z.val (prepend g x))) (LinearMap.mem_ker.mp c.property)
  change E (differentialFormula G (Coind G M) (n+1) c.val.val (prepend g x)) = E 0 at h
  change F (differentialFormula G (Coind G M) n (primitive c.val).val x) = F (c.val.val x)
  simp only [differentialFormula,map_add,map_sum,map_zsmul,map_zero] at h ⊢
  rw [Fin.sum_univ_succ, faceZero] at h
  have first : E (g • c.val.val x) = F (c.val.val x) :=
    congrArg (ev G M (c.val.val x)) (one_mul g)
  simp only [faceSucc,Fin.val_zero,Fin.val_succ,pow_succ (-1 : ℤ) (_ + 1),
    mul_neg_one,neg_smul,Finset.sum_neg_distrib] at h
  rw [zero_add,pow_one,neg_one_smul,← neg_add,← sub_eq_add_neg] at h
  exact (sub_eq_zero.mp h).symm.trans first

theorem effacement : Specs.effacement.{u,v} := by
  intro G _ _ _ _ _ _ M _ _ _ _ _
  refine ⟨?_,?_,coindContinuous,?_⟩
  · intro a b h
    have e : (1 : G) • a = (1 : G) • b := congrArg (evalAt (M := M) (1 : G)) h
    simpa using e
  · intro g m
    exact ContinuousMap.ext fun x => (mul_smul x g m).symm
  · intro n
    suffices ∀ x : ContinuousH G (Coind G M) (n+1), x = 0 from
      ⟨fun x y => (this x).trans (this y).symm⟩
    intro x
    obtain ⟨c,rfl⟩ := GH.continuousClass_surjective (n+1) x
    rw [← map_zero (continuousClass G (Coind G M) (n+1)),GH.continuousClass_succ_eq_iff]
    refine ⟨primitive c.val,?_⟩
    rw [primitive_d,Submodule.coe_zero,sub_zero]
end Contraction

section Derived
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem injectiveAcyclic (J : Coeff.{u,v} G) (hJ : Inj G J) (n : ℕ) :
    Subsingleton (ContinuousH G J.obj (n+1)) := by
  obtain ⟨hi,he,hc,h⟩ := effacement G J.obj
  let B : Coeff.{u,max u v} G := { obj := Coind G J.obj }
  obtain ⟨r,hr,hr'⟩ := hJ B (orbit G J.obj) hi he
  let iH := continuousCohomologyMap (MonoidHom.id G) continuous_id (orbit G J.obj) he (n+1)
  let rH := continuousCohomologyMap (MonoidHom.id G) continuous_id r hr (n+1)
  have left : Function.LeftInverse rH iH := by
    intro x
    obtain ⟨c,rfl⟩ := GH.continuousClass_surjective (n+1) x
    apply congrArg (continuousClass G J.obj (n+1))
    exact Subtype.ext (Subtype.ext (funext fun y => hr' (c.val.val y)))
  exact ⟨fun x y => left.injective ((h n).elim (iH x) (iH y))⟩

variable (R : Resolution.{u,v} G)

/-- At the last step the connecting map induces the quotient by the
image of the invariant projection. Every earlier connecting map in
the shift is invertible because both adjacent injective terms vanish. -/
private theorem derivedAt (n k : ℕ) :
    Nonempty (ContinuousH G (R.B k).obj (n+1) ≃ₗ[ℤ]
      (fixedCoefficients G (R.B (k+n+1)).obj ⊤ ⧸ LinearMap.range (R.fixedP (k+n)))) := by
  induction n generalizing k with
  | zero =>
    obtain ⟨δ,hδ⟩ := GH.continuousCohomology_longExact (R.seq k)
    have sur : Function.Surjective (δ 0) := fun x =>
      (hδ.exact_left 0 x).mp ((injectiveAcyclic _ (R.inj k) 0).elim _ _)
    let e := GH.continuousHZeroEquiv G (R.B (k+1)).obj
    let f := (δ 0).comp e.symm.toLinearMap
    have comm (x : ContinuousH G (R.J k).obj 0) :
        e ((R.seq k).cohomologyP 0 x) =
        R.fixedP k (GH.continuousHZeroEquiv G (R.J k).obj x) := by
      obtain ⟨c,rfl⟩ := GH.continuousClass_surjective 0 x
      rfl
    have ker : LinearMap.ker f = LinearMap.range (R.fixedP k) := by
      ext a
      change δ 0 (e.symm a) = 0 ↔ _
      rw [hδ.exact_right 0]
      constructor
      · rintro ⟨x,hx⟩
        exact ⟨_, (comm x).symm.trans ((congrArg e hx).trans (e.apply_symm_apply a))⟩
      · rintro ⟨b,rfl⟩
        obtain ⟨x,rfl⟩ := (GH.continuousHZeroEquiv G (R.J k).obj).surjective b
        exact ⟨x,by rw [← comm, e.symm_apply_apply]⟩
    exact ⟨(f.quotKerEquivOfSurjective (sur.comp e.symm.surjective)).symm.trans
      (Submodule.quotEquivOfEq _ _ ker)⟩
  | succ n ih =>
    obtain ⟨δ,hδ⟩ := GH.continuousCohomology_longExact (R.seq k)
    have sur : Function.Surjective (δ (n+1)) := fun x =>
      (hδ.exact_left (n+1) x).mp ((injectiveAcyclic _ (R.inj k) (n+1)).elim _ _)
    have inj : Function.Injective (δ (n+1)) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨y,rfl⟩ := (hδ.exact_right (n+1) x).mp hx
      rw [(injectiveAcyclic _ (R.inj k) n).elim y 0, map_zero]
    have step := ih (k+1)
    rw [show k+1+n = k+n.succ by omega] at step
    exact ⟨(LinearEquiv.ofBijective _ ⟨inj,sur⟩).symm.trans step.some⟩

theorem derivedComparison : Specs.derivedComparison.{u,v} := by
  intro G _ _ _ _ _ _ M _ _ _ _ _
  refine ⟨⟨GH.continuousHZeroEquiv G M⟩,?_⟩
  intro R n
  have e := derivedAt R n 0
  rw [Nat.zero_add] at e
  exact e
end Derived

section Enough
open CategoryTheory
variable [CompactSpace G]

private def extendOrbit {A : Type w} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (f : M →+ A) : M →+ Coind G A where
  toFun m := (⟨fun x => f (x • m), continuous_of_discreteTopology.comp
    (continuous_id.smul continuous_const)⟩ : C(G,A))
  map_zero' := ContinuousMap.ext fun x => show f (x • (0 : M)) = 0 by simp
  map_add' a b := ContinuousMap.ext fun x =>
    show f (x • (a+b)) = f (x • a) + f (x • b) by simp

omit [CompactSpace G] in
private theorem extendOrbit_eqv {A : Type w} [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] (f : M →+ A) (g : G) (m : M) :
    extendOrbit (G := G) f (g • m) = g • extendOrbit (G := G) f m :=
  ContinuousMap.ext fun x => congrArg f (mul_smul x g m).symm

private theorem enoughStep (B : Coeff.{u,max u v} G) :
    ∃ (J : Coeff.{u,max u v} G) (i : B.obj →+ J.obj),
      Inj G J ∧ Function.Injective i ∧ ∀ g : G, ∀ b, i (g • b) = g • i b := by
  obtain ⟨P⟩ := EnoughInjectives.presentation (AddCommGrpCat.of B.obj)
  let A := P.J
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let J : Coeff.{u,max u v} G := { obj := Coind G A }
  let f : B.obj →+ A := P.f.hom
  refine ⟨J,extendOrbit (G := G) f,?_,?_,extendOrbit_eqv f⟩
  · intro T i hi he
    let p := AddCommGrpCat.ofHom (evalAt (M := A) (1 : G))
    let j := AddCommGrpCat.ofHom i
    have : Mono j := (AddCommGrpCat.mono_iff_injective _).mpr hi
    have : Injective (AddCommGrpCat.of A) := P.injective
    obtain ⟨r,hr⟩ := Injective.factors p j
    refine ⟨extendOrbit (G := G) r.hom,extendOrbit_eqv _,?_⟩
    intro x
    apply ContinuousMap.ext
    intro g
    change r.hom (g • i x) = ev G A x g
    rw [← he]
    have hh : r.hom (i (g • x)) = ev G A x (1 * g) :=
      ConcreteCategory.congr_hom hr (g • x)
    rwa [one_mul] at hh
  · intro a b h
    have e : f ((1:G) • a) = f ((1:G) • b) := congrArg (evalAt (M := A) (1:G)) h
    rw [one_smul,one_smul] at e
    exact (AddCommGrpCat.mono_iff_injective P.f).mp P.mono e


private theorem enoughSequence (B : Coeff.{u,max u v} G) :
    ∃ (J C : Coeff.{u,max u v} G), Inj G J ∧
      Nonempty (ShortExactCoefficients G B.obj J.obj C.obj) := by
  obtain ⟨J,i,hJ,hi,he⟩ := enoughStep B
  let K := LinearMap.range i.toIntLinearMap
  let p := K.mkQ
  let ρ (g : G) : J.obj →ₗ[ℤ] J.obj :=
    ({ toFun := fun x => g • x, map_zero' := smul_zero g, map_add' := smul_add g } : J.obj →+ J.obj).toIntLinearMap
  have stable (g : G) : K ≤ K.comap (ρ g) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨g • x, he g x⟩
  let a (g : G) := K.mapQ K (ρ g) (stable g)
  have eq (g : G) (x : J.obj) : a g (p x) = p (g • x) := rfl
  let : DistribMulAction G (J.obj ⧸ K) :=
    { smul := fun g x => a g x
      one_smul := by
        intro x
        obtain ⟨y,rfl⟩ := K.mkQ_surjective x
        exact congrArg p (one_smul G y)
      mul_smul := by
        intro g h x
        obtain ⟨y,rfl⟩ := K.mkQ_surjective x
        exact congrArg p (mul_smul g h y)
      smul_zero := fun g => map_zero (a g)
      smul_add := fun g => map_add (a g) }
  let : TopologicalSpace (J.obj ⧸ K) := ⊥
  let : DiscreteTopology (J.obj ⧸ K) := ⟨rfl⟩
  have : ContinuousSMul G (J.obj ⧸ K) := by
    constructor
    apply continuous_prod_of_discrete_right.mpr
    intro x
    obtain ⟨y,rfl⟩ := K.mkQ_surjective x
    exact (continuous_of_discreteTopology (f := p)).comp
      (show Continuous (fun g : G => g • y) from continuous_id.smul continuous_const)
  exact ⟨J,{ obj := J.obj ⧸ K },hJ,
    ⟨⟨i,p.toAddMonoidHom,he,fun g x => (eq g x).symm,hi,
      fun x => Submodule.Quotient.mk_eq_zero K,K.mkQ_surjective⟩⟩⟩

theorem resolutionExists (B : Coeff.{u,max u v} G) :
    ∃ R : Resolution.{u,max u v} G, R.B 0 = B := by
  choose J C hJ S using fun T : Coeff.{u,max u v} G => enoughSequence T
  let Z : ℕ → Coeff.{u,max u v} G := Nat.rec B (fun _ => C)
  exact ⟨⟨Z,fun k => J (Z k),fun k => (S (Z k)).some,fun k => hJ (Z k)⟩,rfl⟩
end Enough

def cohomologyEquiv {N : Type w} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N] (e : M ≃+ N)
    (he : ∀ g : G, ∀ m, e (g • m) = g • e m) (n : ℕ) :
    ContinuousH G M n ≃ₗ[ℤ] ContinuousH G N n := by
  have hs (g : G) (x : N) : e.symm (g • x) = g • e.symm x := by
    apply e.injective
    rw [e.apply_symm_apply,he,e.apply_symm_apply]
  let f := continuousCohomologyMap (MonoidHom.id G) continuous_id e.toAddMonoidHom he n
  let r := continuousCohomologyMap (MonoidHom.id G) continuous_id e.symm.toAddMonoidHom hs n
  exact LinearEquiv.ofLinearMap f r
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨c,rfl⟩ := GH.continuousClass_surjective n x
      apply congrArg (continuousClass G N n)
      exact Subtype.ext (Subtype.ext (funext fun y => e.apply_symm_apply (c.val.val y))))
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨c,rfl⟩ := GH.continuousClass_surjective n x
      apply congrArg (continuousClass G M n)
      exact Subtype.ext (Subtype.ext (funext fun y => e.symm_apply_apply (c.val.val y))))

theorem realization : Specs.realization.{u,v} := by
  intro G _ _ _ _ _ _ M _ _ _ _ _
  let E : ULift.{u} M ≃+ M := AddEquiv.ulift
  let : DistribMulAction G (ULift.{u} M) := AddEquiv.distribMulAction G E
  have : ContinuousSMul G (ULift.{u} M) := by
    constructor
    apply continuous_prod_of_discrete_right.mpr
    intro x
    exact (continuous_of_discreteTopology (f := E.symm)).comp
      (show Continuous (fun g : G => g • E x) from continuous_id.smul continuous_const)
  let B : Coeff.{u,max u v} G := { obj := ULift.{u} M }
  obtain ⟨R,hR⟩ := resolutionExists B
  have iso : ∃ e : M ≃+ (R.B 0).obj, ∀ g : G, ∀ m, e (g • m) = g • e m := by
    rw [hR]
    exact ⟨E.symm,fun _ _ => rfl⟩
  obtain ⟨e,he⟩ := iso
  refine ⟨R,e,he,fun n => ?_⟩
  exact ⟨(cohomologyEquiv e he (n+1)).trans ((derivedComparison G B.obj).2 R n).some⟩

end GeoVolumeTwo.EtaContinuous
