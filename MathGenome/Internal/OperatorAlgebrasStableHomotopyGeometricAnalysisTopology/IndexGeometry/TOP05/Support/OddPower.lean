import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.ChainLongExactSequence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Bockstein
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerDiagonal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerEvaluation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerCartan
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerBoundary

noncomputable section
open CategoryTheory HomologicalComplex JointGeometry.Spectra.Specs
open P202Specs.RelativeSingularChains (Pair inclusion projection relativeMap)
open P202Specs.SingularChains
universe w
namespace IndexGeometry.TOP05.OddPower
open OrdinarySpec ProductSpec BocksteinSpec SmashSpec OddPowerSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

lemma coefficients (p : ℕ) (hp : 0 < p) :
    ∃ s : Sequence (ZMod p) (ZMod (p^2)) (ZMod p),
      (∀ a : ℕ, s.inc a = ↑(p*a)) ∧ (∀ a : ℕ, s.proj a = ↑a) := by
  let : NeZero p := ⟨hp.ne'⟩
  let g : ℤ →+ ZMod (p^2) := (p : ZMod (p^2)) • Int.castAddHom _
  have hg (a : ℤ) : g a = (p : ZMod (p^2)) * a := by
    simp [g, smul_eq_mul]
  have hz : g p = 0 := by
    rw [hg, Int.cast_natCast, ← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
  let i := (ZMod.lift p ⟨g,hz⟩).toIntLinearMap
  let q := ZMod.castHom (show p ∣ p^2 by simp [sq]) (ZMod p)
  have hi (a : ℕ) : i a = ↑(p*a) := by
    change ZMod.lift p ⟨g,hz⟩ (a : ZMod p) = _
    rw [← Int.cast_natCast (R := ZMod p) a, ZMod.lift_coe]
    change g a = _
    rw [hg, Int.cast_natCast, Nat.cast_mul]
  have hq (a : ℕ) : q a = ↑a := map_natCast q a
  have hin : Function.Injective i := by
    apply (injective_iff_map_eq_zero i).mpr
    intro x hx
    rw [← ZMod.natCast_zmod_val x, hi, ZMod.natCast_eq_zero_iff, sq] at hx
    exact (ZMod.natCast_zmod_val x).symm.trans
      ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mul_dvd_mul_left hp hx))
  refine ⟨⟨i,q.toAddMonoidHom.toIntLinearMap,hin,ZMod.castHom_surjective (show p ∣ p^2 by simp [sq]),?_⟩,hi,hq⟩
  ext y
  change (∃ x, i x = y) ↔ q y = 0
  constructor
  · rintro ⟨x,rfl⟩
    rw [← ZMod.natCast_zmod_val x, hi, hq, ZMod.natCast_eq_zero_iff]
    exact dvd_mul_right _ _
  · intro h
    rw [← ZMod.natCast_zmod_val y, hq, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨a,ha⟩ := h
    exact ⟨a, by rw [hi, ← ha, ZMod.natCast_zmod_val]⟩

open Bockstein

/-- Two connecting maps anticommute. Subtract the lift of the relative
cocycle from the coboundary of the lifted extension before dividing by p. -/
lemma anticommute {A D : Type} [AddCommGroup A] [AddCommGroup D]
    {s : Sequence A D A} {K L M : Ch.{w}} {i j k : ℤ}
    [Projective (L.X i)] [Projective (L.X j)]
    (f : K ⟶ L) (g : L ⟶ M) (hfg : f ≫ g = 0)
    {δ : Op K A A i j} {ε : Op M A A j k}
    (hd : Formula s K i j δ) (he : Formula s M j k ε)
    (a : (C K A).cycles i) (b : (C M A).cycles j) (l : L.X i →ₗ[ℤ] A)
    (ha : l.comp (f.f i).hom = valZ K A i a)
    (hb : l.comp (L.d j i).hom = (valZ M A j b).comp (g.f j).hom) :
    ∃ (a' : (C K A).cycles j) (b' : (C M A).cycles k) (m : L.X j →ₗ[ℤ] A),
      cl K A j a' = δ (cl K A i a) ∧ cl M A k b' = -(ε (cl M A j b)) ∧
      m.comp (f.f j).hom = valZ K A j a' ∧
      m.comp (L.d k j).hom = (valZ M A k b').comp (g.f k).hom := by
  obtain ⟨u,hu⟩ := Module.projective_lifting_property s.proj l s.surj
  obtain ⟨v,hv⟩ := (he b).1
  obtain ⟨a',⟨ha',ea⟩,_⟩ := (hd a).2 (u.comp (f.f i).hom) (by
    rw [← LinearMap.comp_assoc, hu, ha])
  obtain ⟨b',⟨hb',eb⟩,_⟩ := (he b).2 v hv
  obtain ⟨m,hm⟩ := factor (K := L) (i := j) s
    (u.comp (L.d j i).hom - v.comp (g.f j).hom) (by
      rw [LinearMap.comp_sub, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hu, hv, hb, sub_self])
  refine ⟨a',-b',m,ea.symm,?_,?_,?_⟩
  · exact (map_neg (cl M A k) b').trans (congrArg Neg.neg eb.symm)
  · apply LinearMap.ext
    intro x
    apply s.inj
    change (s.inc.comp m).comp (f.f j).hom x = (s.inc.comp (valZ K A j a')) x
    rw [hm,ha',LinearMap.sub_comp,LinearMap.comp_assoc,LinearMap.comp_assoc,
      LinearMap.comp_assoc,← ModuleCat.hom_comp,← ModuleCat.hom_comp,← ModuleCat.hom_comp,
      ← comp_f,hfg,zero_f,ModuleCat.hom_zero,LinearMap.comp_zero,sub_zero,f.comm]
  · have hn : valZ M A k (-b') = -valZ M A k b' := map_neg ((C M A).iCycles k).hom b'
    apply LinearMap.ext
    intro x
    apply s.inj
    change (s.inc.comp m).comp (L.d k j).hom x =
      (s.inc.comp (valZ M A k (-b'))).comp (g.f k).hom x
    rw [hm,hn,LinearMap.comp_neg,hb',LinearMap.sub_comp,square,zero_sub,
      LinearMap.neg_comp,LinearMap.comp_assoc,LinearMap.comp_assoc,
      ← ModuleCat.hom_comp,← ModuleCat.hom_comp,g.comm]

lemma singProjective (X : TopCat.{w}) (i : ℤ) : Projective ((sing.obj X).X i) := by
  by_cases h : 0 ≤ i
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact ModuleCat.projective_of_free
      (Finsupp.basisSingleOne.map (ordinaryNonnegativeIso ℤ ℤ X n).symm.toLinearEquiv)
  · exact (P202.SingularChains.ordinary_negative_chains ℤ ℤ X i (by omega)).projective

lemma bockstein_boundary {p : ℕ} {s : Sequence (ZMod p) (ZMod (p^2)) (ZMod p)}
    {β : Beta.{w} p}
    (hβ : ∀ X (n : ℕ), Formula s (Chains.integralChains X) n ((n+1 : ℕ) : ℤ) (β X n))
    (X : Pair.{w}) (n : ℕ) (x : Coh p (absPair X.sub) n) (y : Coh p X (n+1))
    (h : Boundary X x y) : Boundary X (β _ n x) (-(β X (n+1) y)) := by
  obtain ⟨a,b,l,ea,eb,ha,hb⟩ := h
  let := singProjective X.sub
  let := singProjective X.space
  obtain ⟨δ,hd,_⟩ := Bockstein.construct s
    (show (n : ℤ)+1=((n+1 : ℕ) : ℤ) by omega) (sing.obj X.sub)
  obtain ⟨a',b',m,ea',eb',ha',hb'⟩ := anticommute (inclusion sing X) (projection sing X)
    (CategoryTheory.Limits.cokernel.condition _) hd (hβ X (n+1)) a b l ha hb
  refine ⟨a',b',m,ea'.trans ?_,eb'.trans ?_,ha',hb'⟩
  · exact (congrArg δ ea).trans
      (Bockstein.natural (projection sing (absPair X.sub)) hd (hβ _ n) x)
  · exact congrArg Neg.neg (congrArg (β X (n+1)) eb)

theorem bockstein : OddPowerSpec.bockstein.{w} := by
  intro p hp _
  obtain ⟨s,hi,hq⟩ := coefficients p hp.pos
  have ex (X : Pair.{w}) (n : ℕ) := (Bockstein.relative s
    (show (n : ℤ)+1=((n+1 : ℕ) : ℤ) by omega) X).exists
  choose β hβ using ex
  refine ⟨s,hi,hq,β,hβ,?_,?_,bockstein_boundary hβ⟩
  · intro X Y f n x
    exact Bockstein.natural (relativeMap sing f) (hβ X n) (hβ Y n) x
  · intro X Y n x z y hy
    exact (Bockstein.stability s X Y n z).2 _ _ (hβ _ n) (hβ _ (n+1)) x y hy

open Top03.Products.Expected (productSubspaces)
open scoped TensorProduct
set_option maxHeartbeats 1600000
variable {p : ℕ}

abbrev reduction (p : ℕ) := (Int.castRingHom (ZMod p)).toAddMonoidHom.toIntLinearMap

lemma cross_reduction {X Y : TopCat.{w}} {n : ℕ} (a : Co X n (ZMod p)) (z : Co Y 1 ℤ) :
    cross (times (ZMod p)) rfl a z =
      cross (LinearMap.mul ℤ (ZMod p)) rfl a ((reduction p).comp z) := by
  have h : (TensorProduct.lift (times (ZMod p))).comp (TensorProduct.map a z) =
      (TensorProduct.lift (LinearMap.mul ℤ (ZMod p))).comp
        (TensorProduct.map a ((reduction p).comp z)) := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change TensorProduct.lift (times (ZMod p)) (TensorProduct.map a z (x ⊗ₜ[ℤ] y)) =
      TensorProduct.lift (LinearMap.mul ℤ (ZMod p))
        (TensorProduct.map a ((reduction p).comp z) (x ⊗ₜ[ℤ] y))
    simp only [TensorProduct.map_tmul,TensorProduct.lift.tmul]
    change z y • a x = a x * (↑(z y) : ZMod p)
    rw [zsmul_eq_mul,mul_comm]
  unfold cross
  simp only [← LinearMap.comp_assoc,h]

/-- One reduced class works for all left degrees and all choices of
representatives of the two exterior product operations. -/
lemma reduce_right (p : ℕ) (X Y : Pair.{w}) (hx : IsOpen X.subspace) (hy : IsOpen Y.subspace)
    (z : Chains.relativeCohomology Y ℤ (1 : ℤ)) :
    ∃ u : Coh p Y 1, ∀ n (μ : CrossOp X Y (ZMod p) ℤ (ZMod p) n 1)
      (ν : CrossOp X Y (ZMod p) (ZMod p) (ZMod p) n 1),
      RepresentsCross X Y (times (ZMod p)) n 1 μ →
      RepresentsCross X Y (LinearMap.mul ℤ (ZMod p)) n 1 ν →
      ∀ x, μ x z = ν x u := by
  obtain ⟨b,rfl⟩ := RelativeLaws.reps Y ℤ 1 z
  obtain ⟨v,hv⟩ := Bockstein.makeZ (K := Chains.integralChains Y) (j := (↑(1 : ℕ) : ℤ))
    ((reduction p).comp (valZ _ ℤ _ b)) (by rw [LinearMap.comp_assoc,Bockstein.closed,LinearMap.comp_zero])
  have ev : rVal Y _ 1 v = (reduction p).comp (rVal Y ℤ 1 b) :=
    congrArg (fun l => LinearMap.comp l (relCoord Y 1)) hv
  refine ⟨rClass Y _ 1 v,?_⟩
  intro n μ ν hm hn x
  obtain ⟨a,rfl⟩ := RelativeLaws.reps X (ZMod p) n x
  obtain ⟨c,hc,ec⟩ := hm a b
  obtain ⟨d,hd,ed⟩ := hn a v
  let T := productSubspaces X Y
  have ho : T.IsOpen := ⟨hx.preimage continuous_fst,hy.preimage continuous_snd⟩
  have hi := OrdinaryProducts.toSum_iso T (ZMod p) (n+1) (.inl ho)
  apply (ModuleCat.mono_iff_injective (toSum T (ZMod p) (n+1))).mp inferInstance
  rw [ec,ed]
  exact congrArg (sClass T _ _) (OrdinaryProducts.sVal_inj T _ _ (by rw [hc,hd,ev,cross_reduction]))

variable (P : Powers.{w} p)

def ExternalCartan : Prop :=
  ∀ X Y : Pair.{w}, IsOpen X.subspace → IsOpen Y.subspace →
    ∀ c : ∀ m n, CrossOp X Y (ZMod p) (ZMod p) (ZMod p) m n,
    (∀ m n, RepresentsCross X Y (LinearMap.mul ℤ (ZMod p)) m n (c m n)) →
    ∀ i m n x y, P (productSubspaces X Y).unionPair i (m+n) (c m n x y) =
      ∑ j ∈ Finset.HasAntidiagonal.antidiagonal i, (if h : j.1+j.2=i then
        regrade (by unfold deg; rw [← h]; ring) (c _ _ (P X j.1 m x) (P Y j.2 n y)) else 0)

lemma regrade_zero {X : Pair.{w}} {m n : ℕ} (h : m=n) :
    regrade h (0 : Coh p X m) = 0 := by subst n; rfl

lemma regrade_cross {X Y : Pair.{w}} {m n k l : ℕ} (h : n=k) (e : m+n=l) (g : l=m+k)
    (c : ∀ a b, CrossOp X Y (ZMod p) (ZMod p) (ZMod p) a b)
    (x : Coh p X m) (y : Coh p Y n) :
    regrade g (regrade e (c m n x y)) = c m k x (regrade h y) := by
  subst k l
  rfl

lemma cartan_one
    (norm : ∀ X n x, regrade (by simp [deg]) (P X 0 n x) = (x : Coh p X n))
    (unst : ∀ X i n, n < 2*i → P X i n = 0)
    (cart : ExternalCartan P)
    (X Y : Pair.{w}) (hx : IsOpen X.subspace) (hy : IsOpen Y.subspace)
    (c : ∀ m n, CrossOp X Y (ZMod p) (ZMod p) (ZMod p) m n)
    (hc : ∀ m n, RepresentsCross X Y (LinearMap.mul ℤ (ZMod p)) m n (c m n))
    (i n : ℕ) (x : Coh p X n) (z : Coh p Y 1) :
    regrade (show deg p i (n+1)=deg p i n+1 by unfold deg; omega)
      (P (productSubspaces X Y).unionPair i (n+1) (c n 1 x z)) =
        c _ 1 (P X i n x) z := by
  rw [cart X Y hx hy c hc,Finset.sum_eq_single_of_mem (i,0)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero i))]
  · rw [dite_eq_left (show (i,0).1+(i,0).2=i from rfl),
      regrade_cross (show deg p 0 1=1 by simp [deg]) _ _ c, norm]
  · rintro ⟨a,b⟩ hab hne
    have h : a+b=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hb : 1 < 2*b := by
      by_contra he
      exact hne (Prod.ext (show a=i by omega) (show b=0 by omega))
    dsimp only
    rw [dite_eq_left h,unst Y b 1 hb,LinearMap.zero_apply,map_zero,regrade_zero]

lemma pull_grade {X Y : Pair.{w}} (f : X ⟶ Y) {m n : ℕ} (e : m=n) (x : Coh p Y m) :
    hPull f (ZMod p) n (regrade e x) = regrade e (hPull f (ZMod p) m x) := by
  subst n
  rfl

/-- Stability follows from external Cartan even for the relational version
of right multiplication, where no inverse to collapse is specified. -/
lemma stability_of_cartan
    (nat : ∀ {X Y : Pair.{w}} (f : X ⟶ Y) i n x,
      P X i n (hPull f (ZMod p) n x) = hPull f (ZMod p) _ (P Y i n x))
    (norm : ∀ X n x, regrade (by simp [deg]) (P X 0 n x) = (x : Coh p X n))
    (unst : ∀ X i n, n < 2*i → P X i n = 0)
    (cart : ExternalCartan P)
    (X Y : BasedSpace.{w}) (i n : ℕ) (x : Coh p (pt X) n) (z : R Y ℤ 1)
    (y : Coh p (pt (Spaces.smashProduct X Y)) (n+1))
    (h : RightProduct X Y n x z y) :
    RightProduct X Y (deg p i n) (P (pt X) i n x) z
      (regrade (by unfold deg; omega) (P (pt (Spaces.smashProduct X Y)) i (n+1) y)) := by
  obtain ⟨μ,b,hm,hb,hy⟩ := h
  have ho := SmashComparison.thick_open X
  have hp := SmashComparison.thick_open Y
  obtain ⟨ν,hn,_⟩ := OrdinaryProducts.crossClasses (thick X) (thick Y) (ZMod p) ℤ (ZMod p)
    (times (ZMod p)) (deg p i n) 1 (.inl ⟨ho,hp⟩)
  choose c hc using fun m k => (OrdinaryProducts.crossClasses (thick X) (thick Y)
    (ZMod p) (ZMod p) (ZMod p) (LinearMap.mul ℤ (ZMod p)) m k (.inl ⟨ho,hp⟩)).exists
  obtain ⟨u,hu⟩ := reduce_right p (thick X) (thick Y) ho hp (hPull (down Y) ℤ 1 z)
  have e : deg p i (n+1) = deg p i n+1 := by unfold deg; omega
  refine ⟨ν,regrade e (P (fat X Y) i (n+1) b),hn,?_,?_⟩
  · rw [pull_grade,← nat,hb,hu n μ _ hm (hc n 1),hu _ ν _ hn (hc _ 1),
      cartan_one P norm unst cart _ _ ho hp c hc, nat]
  · rw [pull_grade,pull_grade,← nat,← nat,hy]

open CategoryTheory.Limits
open P202Specs.RelativeCupProduct (TwoSubspaces sumInclusion sumProjection sumQuotient)

abbrev twice (X : Pair.{w}) : TwoSubspaces := ⟨X.space,X.subspace,X.subspace⟩

/-- Quotient by two copies of the same subgroup. -/
def duplicate (X : Pair.{w}) : Chains.integralChains X ⟶ sumQuotient ℤ (twice X) :=
  cokernel.desc (inclusion sing X) (sumProjection ℤ (twice X)) (by
    have h := congrArg (fun f => biprod.inl ≫ f) (cokernel.condition (sumInclusion ℤ (twice X)))
    simp only [sumInclusion,biprod.inl_desc_assoc,comp_zero] at h
    exact h)

lemma duplicate_val (X : Pair.{w}) (p n : ℕ) (a : (SC (twice X) (ZMod p)).cycles (n : ℤ)) :
    rVal X (ZMod p) n (cyclesMap ((contra (ZMod p)).map (duplicate X).op) (n : ℤ) a) =
      sVal (twice X) (ZMod p) n a := by
  let f := (contra (ZMod p)).map (duplicate X).op
  have he := congrArg (fun k => k a) (cyclesMap_i f (n : ℤ))
  change (RC X (ZMod p)).iCycles (n : ℤ) (cyclesMap f (n : ℤ) a) =
    f.f (n : ℤ) ((SC (twice X) (ZMod p)).iCycles (n : ℤ) a) at he
  change relVal X (ZMod p) n ((RC X (ZMod p)).iCycles _ _) = _
  rw [he]
  apply LinearMap.ext
  intro x
  apply congrArg (show (sumQuotient ℤ (twice X)).X (n : ℤ) →ₗ[ℤ] ZMod p from
    (SC (twice X) (ZMod p)).iCycles _ a)
  have h : projection sing X ≫ duplicate X = sumProjection ℤ (twice X) := cokernel.π_desc _ _ _
  have e := congrArg (fun g => g.f (n : ℤ)) h
  rw [comp_f] at e
  change ((ordinaryNonnegativeIso ℤ ℤ X.space n).inv ≫ (projection sing X).f (n : ℤ) ≫
    (duplicate X).f (n : ℤ)) x =
    ((ordinaryNonnegativeIso ℤ ℤ X.space n).inv ≫ (sumProjection ℤ (twice X)).f (n : ℤ)) x
  rw [e]

private def intLinear {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ M] [Module ℤ N] (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by simpa only [Int.cast_id, RingHom.id_apply] using map_intCast_smul f ℤ ℤ r x

def cups (p : ℕ) (X : Pair.{w}) : Cups p X := fun m n =>
  intLinear ((LinearMap.llcomp ℤ _ _ _ (homologyMap ((contra (ZMod p)).map (duplicate X).op)
    ((m+n : ℕ) : ℤ)).hom).comp
      (OrdinaryProducts.sumClassProduct (twice X) (LinearMap.mul ℤ (ZMod p)) m n)).toAddMonoidHom

theorem cups_spec (p : ℕ) (X : Pair.{w}) : IsCup (cups p X) := by
  intro m n a b
  let f := (contra (ZMod p)).map (duplicate X).op
  let c := OrdinaryProducts.cupCycles (twice X) (LinearMap.mul ℤ (ZMod p)) m n a b
  refine ⟨cyclesMap f ((m+n : ℕ) : ℤ) c,
    (duplicate_val X p (m+n) c).trans (OrdinaryProducts.cupCycles_val (twice X) _ a b),?_⟩
  change _ = homologyMap f ((m+n : ℕ) : ℤ)
    (OrdinaryProducts.sumClassProduct (twice X) (LinearMap.mul ℤ (ZMod p)) m n
      (rClass (twice X).leftPair _ m a) (rClass (twice X).rightPair _ n b))
  rw [OrdinaryProducts.sumClassProduct_apply]
  exact (congrArg (fun k => k c) (homologyπ_naturality f ((m+n : ℕ) : ℤ))).symm

lemma cup_unique {X : Pair.{w}} {c c' : Cups p X} (h : IsCup c) (h' : IsCup c') : c = c' := by
  funext m n
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  obtain ⟨a,rfl⟩ := RelativeLaws.reps X (ZMod p) m x
  obtain ⟨b,rfl⟩ := RelativeLaws.reps X (ZMod p) n y
  obtain ⟨u,hu,eu⟩ := h m n a b
  obtain ⟨v,hv,ev⟩ := h' m n a b
  rw [← eu,← ev,OddEvaluation.val_inj (hu.trans hv.symm)]

/-- All the laws hold for a single family. In particular the comparison
diagonals used to establish normalization and Cartan leave the chosen family
unchanged. -/
theorem reducedPowers : OddPowerSpec.reducedPowers.{w} := by
  intro p hp ho
  obtain ⟨D⟩ := OddDiagonal.existence.{w} p hp ho
  obtain ⟨P,hP,hnat,hunst,htop⟩ := OddEvaluation.construction p hp ho D
  have hnorm := OddBoundary.normalization p hp ho D P hP
  obtain ⟨hint,hext⟩ := OddCartan.cartan p hp ho D P hP
  refine ⟨P, @hnat, hnorm, hunst, stability_of_cartan P @hnat hnorm hunst hext,
    OddBoundary.preservation p hp ho D P hP, ?_, hext⟩
  intro X
  have hc := cups_spec p X
  exact ⟨cups p X, hc, htop X _ hc, hint X _ hc⟩

section Transgression

open P202Specs.ChainLES (connecting DegreewiseShortExact)

private lemma cycle_of_value (K : CochainComplex (ModuleCat.{w} ℤ) ℤ) {i j : ℤ}
    (h : (ComplexShape.up ℤ).next i = j) (a : K.cycles i)
    (ha : K.d i j (K.iCycles i a) = 0) :
    K.cyclesMk (K.iCycles i a) j h ha = a := by
  apply (ModuleCat.mono_iff_injective (K.iCycles i)).mp inferInstance
  exact K.i_cyclesMk _ j h ha

/-- Characterization of the positive connecting morphism by the cochain
extension and its differential. Short exactness supplies both lifts. -/
private lemma connecting_iff
    (S : ShortComplex (CochainComplex (ModuleCat.{w} ℤ) ℤ))
    (h : DegreewiseShortExact S) (i j : ℤ) (e : (ComplexShape.up ℤ).Rel i j)
    (x : S.X₃.homology i) (y : S.X₁.homology j) :
    (∃ (a : S.X₃.cycles i) (b : S.X₁.cycles j) (l : S.X₂.X i),
      S.X₃.homologyπ i a = x ∧ S.X₁.homologyπ j b = y ∧
      S.g.f i l = S.X₃.iCycles i a ∧ S.X₂.d i j l = S.f.f j (S.X₁.iCycles j b)) ↔
      connecting h i j e x = y := by
  let k := (ComplexShape.up ℤ).next j
  have compute (a : S.X₃.cycles i) (b : S.X₁.cycles j) (l : S.X₂.X i)
      (ha : S.g.f i l = S.X₃.iCycles i a) (hb : S.X₂.d i j l = S.f.f j (S.X₁.iCycles j b)) :
      connecting h i j e (S.X₃.homologyπ i a) = S.X₁.homologyπ j b := by
    have da : S.X₃.d i j (S.X₃.iCycles i a) = 0 := congrArg (fun f => f a) (S.X₃.iCycles_d i j)
    have db : S.X₁.d j k (S.X₁.iCycles j b) = 0 := congrArg (fun f => f b) (S.X₁.iCycles_d j k)
    have eq := P202.ChainLES.lift_formula S h i j e _ da l ha _ hb.symm db
    change connecting h i j e (S.X₃.homologyπ i
      (S.X₃.cyclesMk (S.X₃.iCycles i a) j ((ComplexShape.up ℤ).next_eq' e) da)) =
      S.X₁.homologyπ j (S.X₁.cyclesMk (S.X₁.iCycles j b) k rfl db) at eq
    rwa [cycle_of_value,cycle_of_value] at eq
  constructor
  · rintro ⟨a,b,l,rfl,rfl,ha,hb⟩
    exact compute a b l ha hb
  · intro he
    obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective (S.X₃.homologyπ i)).mp inferInstance x
    have da : S.X₃.d i j (S.X₃.iCycles i a) = 0 := congrArg (fun f => f a) (S.X₃.iCycles_d i j)
    obtain ⟨l,ha,z,⟨hz,dz⟩,_⟩ := P202.ChainLES.lifts_exist S h i j e _ da
    let b := S.X₁.cyclesMk z k rfl (dz k)
    have eb : S.X₁.iCycles j b = z := S.X₁.i_cyclesMk z k rfl (dz k)
    have hb : S.X₂.d i j l = S.f.f j (S.X₁.iCycles j b) := by rw [eb]; exact hz.symm
    exact ⟨a,b,l,rfl,(compute a b l ha hb).symm.trans he,ha,hb⟩

/-- The ordinary connecting map of the pair, using the absolute comparison
from the pair with empty subspace on the source. -/
def pairBoundary (p : ℕ) (X : Pair.{w}) (n : ℕ) :
    Coh p (absPair X.sub) n →ₗ[ℤ] Coh p X (n+1) :=
  (connecting (Ordinary.pairs X (ZMod p)).2.choose (n : ℤ) ((n+1 : ℕ) : ℤ)
    (by simp)).hom.comp (back (projection sing (absPair X.sub)) (ZMod p) n).hom

lemma boundary_iff {X : Pair.{w}} {n : ℕ} {x : Coh p (absPair X.sub) n} {y : Coh p X (n+1)} :
    Boundary X x y ↔ pairBoundary p X n x = y :=
  connecting_iff _ (Ordinary.pairs X (ZMod p)).2.choose (n : ℤ) ((n+1 : ℕ) : ℤ)
    (by simp) (back (projection sing (absPair X.sub)) (ZMod p) n x) y

/-- In particular, take f to be a fibration (E,F) → (B,*) with its fiber
over the basepoint. The transgression relation only needs a map of pairs. -/
theorem power_transgression (hP : Laws P) {X B : Pair.{w}} (f : X ⟶ B) (i n : ℕ)
    (x : Coh p (absPair X.sub) n) (y : Coh p B (n+1))
    (h : pairBoundary p X n x = hPull f (ZMod p) (n+1) y) :
    pairBoundary p X (deg p i n) (P _ i n x) = hPull f (ZMod p) (deg p i n+1)
      (regrade (by unfold deg; omega) (P B i (n+1) y)) := by
  rw [pull_grade, ← hP.1]
  exact boundary_iff.mp (hP.2.2.2.2.1 X i n x _ (boundary_iff.mpr h))

/-- The coefficient boundary has odd degree, giving a minus sign on the
transgressed base class. -/
theorem bockstein_transgression {s : Sequence (ZMod p) (ZMod (p^2)) (ZMod p)}
    {β : Beta.{w} p}
    (hβ : ∀ X (n : ℕ), Formula s (Chains.integralChains X) n ((n+1 : ℕ) : ℤ) (β X n))
    {X B : Pair.{w}} (f : X ⟶ B) (n : ℕ)
    (x : Coh p (absPair X.sub) n) (y : Coh p B (n+1))
    (h : pairBoundary p X n x = hPull f (ZMod p) (n+1) y) :
    pairBoundary p X (n+1) (β _ n x) = hPull f (ZMod p) (n+2) (-(β B (n+1) y)) := by
  rw [map_neg, ← Bockstein.pull_natural f (hβ X (n+1)) (hβ B (n+1))]
  exact boundary_iff.mp (bockstein_boundary hβ X n x _ (boundary_iff.mpr h))

end Transgression

end IndexGeometry.TOP05.OddPower
