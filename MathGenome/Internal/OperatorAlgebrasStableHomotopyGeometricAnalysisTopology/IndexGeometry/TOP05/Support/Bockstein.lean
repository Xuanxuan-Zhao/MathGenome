import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Products
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bockstein

noncomputable section
open CategoryTheory HomologicalComplex JointGeometry.Spectra.Specs
open P202Specs.RelativeSingularChains (Pair)
universe u v t w
namespace IndexGeometry.TOP05.Bockstein
open OrdinarySpec ProductSpec SmashSpec BocksteinSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B : Type u} {D : Type v} {A : Type t}
  [AddCommGroup B] [AddCommGroup D] [AddCommGroup A]
  {K L : Ch.{w}} {i j : ℤ}

abbrev cl (K : Ch.{w}) (A : Type t) [AddCommGroup A] (i : ℤ) :=
  ((C K A).homologyπ i).hom

lemma reps (K : Ch.{w}) (A : Type t) [AddCommGroup A] (i : ℤ) :
    Function.Surjective (cl K A i) :=
  (ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi ((C K A).homologyπ i))

lemma zero_iff (h : i+1=j) (a : (C K A).cycles j) :
    cl K A j a = 0 ↔ ∃ x : K.X i →ₗ[ℤ] A, x.comp (K.d j i).hom = valZ K A j a := by
  let sh := (ComplexShape.down ℤ).symm
  have hp : sh.prev j = i := sh.prev_eq' h
  refine (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ ((C K A).sc j) a).trans ?_
  change (∃ x : (C K A).X (sh.prev j), (C K A).d _ j x = (C K A).iCycles j a) ↔ _
  rw [hp]
  rfl

lemma closed (a : (C K A).cycles i) (j : ℤ) :
    (valZ K A i a).comp (K.d j i).hom = 0 :=
  congrArg (fun f => f a) ((C K A).iCycles_d i j)

lemma makeZ (b : K.X j →ₗ[ℤ] B) (hb : b.comp (K.d (j+1) j).hom = 0) :
    ∃ z : (C K B).cycles j, valZ K B j z = b := by
  let S := (C K B).sc j
  have hz : b ∈ S.g.hom.ker := by
    change (C K B).d j ((ComplexShape.down ℤ).symm.next j) b = 0
    rw [((ComplexShape.down ℤ).symm).next_eq' (show j+1=j+1 from rfl)]
    exact hb
  exact ⟨S.moduleCatCyclesIso.inv ⟨b,hz⟩,
    congrArg (fun f => f ⟨b,hz⟩) S.moduleCatCyclesIso_inv_iCycles⟩

variable (s : Sequence B D A)

lemma factor [Projective (K.X i)] (l : K.X i →ₗ[ℤ] D) (h : s.proj.comp l = 0) :
    ∃ b : K.X i →ₗ[ℤ] B, s.inc.comp b = l := by
  have hm (x) : l x ∈ s.inc.range := by
    rw [s.exactness]
    exact DFunLike.congr_fun h x
  obtain ⟨b,hb⟩ := Module.projective_lifting_property s.inc.rangeRestrict
    (l.codRestrict _ hm) s.inc.surjective_rangeRestrict
  exact ⟨b, LinearMap.ext fun x => congrArg Subtype.val (DFunLike.congr_fun hb x)⟩

lemma square (l : K.X i →ₗ[ℤ] D) (j k : ℤ) :
    (l.comp (K.d j i).hom).comp (K.d k j).hom = 0 := by
  rw [LinearMap.comp_assoc, ← ModuleCat.hom_comp, K.d_comp_d, ModuleCat.hom_zero,
    LinearMap.comp_zero]

lemma preimage [Projective (K.X j)] (a : (C K A).cycles i) (l : K.X i →ₗ[ℤ] D)
    (hl : s.proj.comp l = valZ K A i a) :
    ∃ b : (C K B).cycles j, s.inc.comp (valZ K B j b) = l.comp (K.d j i).hom := by
  obtain ⟨b,hb⟩ := factor s (l.comp (K.d j i).hom) (by
    rw [← LinearMap.comp_assoc, hl, closed])
  obtain ⟨z,hz⟩ := makeZ b (by
    apply LinearMap.ext
    intro x
    apply s.inj
    change (s.inc.comp b).comp (K.d (j+1) j).hom x = s.inc 0
    rw [hb, square, map_zero, LinearMap.zero_apply])
  exact ⟨z, by rw [hz,hb]⟩

/-- The relation on classes before proving independence of choices. -/
def Graph (K : Ch.{w}) (i j : ℤ) (x : H K A i) (y : H K B j) : Prop :=
  ∃ (a : (C K A).cycles i) (b : (C K B).cycles j) (l : K.X i →ₗ[ℤ] D),
    s.proj.comp l = valZ K A i a ∧ s.inc.comp (valZ K B j b) = l.comp (K.d j i).hom ∧
    cl K A i a = x ∧ cl K B j b = y

variable {s} {x x' : H K A i} {y y' : H K B j}

lemma Graph.sub (h : Graph s K i j x y) (g : Graph s K i j x' y') :
    Graph s K i j (x-x') (y-y') := by
  obtain ⟨a,b,l,ha,hb,rfl,rfl⟩ := h
  obtain ⟨c,d,m,hc,hd,rfl,rfl⟩ := g
  refine ⟨a-c,b-d,l-m,?_,?_,map_sub _ _ _,map_sub _ _ _⟩
  · rw [LinearMap.comp_sub,ha,hc]
    exact (map_sub ((C K A).iCycles i).hom a c).symm
  · have e : valZ K B j (b-d) = valZ K B j b - valZ K B j d :=
      map_sub ((C K B).iCycles j).hom b d
    rw [e,LinearMap.comp_sub,hb,hd,LinearMap.sub_comp]

/-- If the input is a boundary, subtract a lifted primitive’s differential. -/
lemma Graph.zero [∀ n, Projective (K.X n)] (h : i+1=j) (g : Graph s K i j 0 y) :
    y = 0 := by
  obtain ⟨a,b,l,ha,hb,hz,rfl⟩ := g
  obtain ⟨r,hr⟩ := (zero_iff (show i-1+1=i by omega) a).mp hz
  obtain ⟨m,hm⟩ := Module.projective_lifting_property s.proj r s.surj
  obtain ⟨u,hu⟩ := factor s (l - m.comp (K.d i (i-1)).hom) (by
    rw [LinearMap.comp_sub,← LinearMap.comp_assoc,hm,hr,ha,sub_self])
  apply (zero_iff h b).mpr
  refine ⟨u,LinearMap.ext fun z => s.inj ?_⟩
  change ((s.inc.comp u).comp (K.d j i).hom) z = s.inc.comp (valZ K B j b) z
  rw [hu,LinearMap.sub_comp,square,sub_zero,hb]

lemma uniqueZ (s : Sequence B D A) {a b : (C K B).cycles j}
    (h : s.inc.comp (valZ K B j a) = s.inc.comp (valZ K B j b)) : a = b := by
  apply (ModuleCat.mono_iff_injective ((C K B).iCycles j)).mp inferInstance
  exact LinearMap.ext fun x => s.inj (DFunLike.congr_fun h x)

lemma computes {δ : Op K A B i j} (hd : Formula s K i j δ)
    (a : (C K A).cycles i) (b : (C K B).cycles j) (l : K.X i →ₗ[ℤ] D)
    (hl : s.proj.comp l = valZ K A i a)
    (hb : s.inc.comp (valZ K B j b) = l.comp (K.d j i).hom) :
    δ (cl K A i a) = cl K B j b := by
  obtain ⟨c,⟨hc,e⟩,_⟩ := (hd a).2 l hl
  rwa [uniqueZ s (hb.trans hc.symm)]

lemma construct (s : Sequence B D A) (h : i+1=j) (K : Ch.{w}) [∀ n, Projective (K.X n)] :
    ∃! δ, Formula s K i j δ := by
  have total (x : H K A i) : ∃ y, Graph s K i j x y := by
    obtain ⟨a,rfl⟩ := reps K A i x
    obtain ⟨l,hl⟩ := Module.projective_lifting_property s.proj (valZ K A i a) s.surj
    obtain ⟨b,hb⟩ := preimage (j := j) s a l hl
    exact ⟨_,a,b,l,hl,hb,rfl,rfl⟩
  choose f hf using total
  have eq (x y) (g : Graph s K i j x y) : f x = y := by
    apply sub_eq_zero.mp
    have e := (hf x).sub g
    rw [sub_self] at e
    exact e.zero h
  have sub (x y) : f (x-y) = f x - f y := eq _ _ ((hf x).sub (hf y))
  have z : f 0 = 0 := (hf 0).zero h
  let g : H K A i →+ H K B j :=
    { toFun := f
      map_zero' := z
      map_add' := fun x y => sub_eq_iff_eq_add.mp (by rw [← sub,add_sub_cancel_right]) }
  let δ : Op K A B i j := { g with
    map_smul' := by
      intro r x
      exact (congrArg g (int_smul_eq_zsmul (H K A i).isModule r x)).trans
        ((map_zsmul g r x).trans (int_smul_eq_zsmul (H K B j).isModule r (g x)).symm) }
  refine ⟨δ,?_,?_⟩
  · intro a
    refine ⟨Module.projective_lifting_property s.proj (valZ K A i a) s.surj,?_⟩
    intro l hl
    obtain ⟨b,hb⟩ := preimage (j := j) s a l hl
    exact ⟨b,⟨hb,eq _ _ ⟨a,b,l,hl,hb,rfl,rfl⟩⟩,fun _ e => uniqueZ s (e.1.trans hb.symm)⟩
  · intro ε he
    apply LinearMap.ext
    intro x
    obtain ⟨a,b,l,hl,hb,hx,hy⟩ := hf x
    change ε x = f x
    rw [← hy, ← hx, computes he a b l hl hb]

abbrev pullZ (f : K ⟶ L) (A : Type t) [AddCommGroup A] (i : ℤ) :=
  cyclesMap ((contra A).map f.op) i

lemma pull_val (f : K ⟶ L) (a : (C L A).cycles i) :
    valZ K A i (pullZ f A i a) = (valZ L A i a).comp (f.f i).hom :=
  congrArg (fun k => k a) (cyclesMap_i ((contra A).map f.op) i)

lemma pull_cl (f : K ⟶ L) (a : (C L A).cycles i) :
    back f A i (cl L A i a) = cl K A i (pullZ f A i a) :=
  congrArg (fun k => k a) (homologyπ_naturality ((contra A).map f.op) i)

lemma natural (f : K ⟶ L) {δ : Op K A B i j} {ε : Op L A B i j}
    (hd : Formula s K i j δ) (he : Formula s L i j ε) (x : H L A i) :
    δ (back f A i x) = back f B j (ε x) := by
  obtain ⟨a,rfl⟩ := reps L A i x
  obtain ⟨l,hl⟩ := (he a).1
  obtain ⟨b,⟨hb,_⟩,_⟩ := (he a).2 l hl
  rw [computes he a b l hl hb,pull_cl,pull_cl]
  apply computes hd _ _ (l.comp (f.f i).hom)
  · rw [pull_val,← LinearMap.comp_assoc,hl]
  · rw [pull_val,← LinearMap.comp_assoc,hb,LinearMap.comp_assoc,LinearMap.comp_assoc,
      ← ModuleCat.hom_comp,← ModuleCat.hom_comp,f.comm]

lemma relative (s : Sequence B D A) (h : i+1=j) (P : Pair.{w}) :
    ∃! δ, Formula s (Chains.integralChains P) i j δ := by
  let (n : ℤ) := P202.RelativeCupProduct.ordinary_relative_projective ℤ P n
  exact construct s h _

theorem connecting : BocksteinSpec.connecting.{u,v,t,w} := by
  intro B D A _ _ _ s i j h
  exact ⟨fun K _ => construct s h K,relative s h,fun f _ _ hd he => natural f hd he⟩

open P202Specs.AlexanderWhitney P202Specs.SingularChains
open P202Specs.RelativeCupProduct (sumQuotient sumToUnion)
open Top03.Products.Expected (productSubspaces)
open scoped TensorProduct

lemma cross_coeff {X Y : TopCat.{w}} {n : ℕ} (f : A →ₗ[ℤ] B)
    (a : Co X n A) (z : Co Y 1 ℤ) :
    f.comp (cross (times A) rfl a z) = cross (times B) rfl (f.comp a) z := by
  have h : f.comp ((TensorProduct.lift (times A)).comp (TensorProduct.map a z)) =
      (TensorProduct.lift (times B)).comp (TensorProduct.map (f.comp a) z) := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change f (TensorProduct.lift (times A) (TensorProduct.map a z (x ⊗ₜ[ℤ] y))) = TensorProduct.lift (times B) (TensorProduct.map (f.comp a) z (x ⊗ₜ[ℤ] y))
    simp only [LinearMap.comp_apply,TensorProduct.map_tmul,TensorProduct.lift.tmul]
    exact map_zsmul f (z y) (a x)
  unfold cross
  simp only [← LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc] at h
  rw [h]

abbrev RelOp (P : Pair.{w}) (A : Type t) (B : Type u) [AddCommGroup A] [AddCommGroup B]
    (n : ℕ) := Op (Chains.integralChains P) A B n ((n+1 : ℕ) : ℤ)

lemma pull_natural {P Q : Pair.{w}} {n : ℕ} (f : P ⟶ Q)
    {δ : RelOp P A B n} {ε : RelOp Q A B n}
    (hd : Formula s _ _ _ δ) (he : Formula s _ _ _ ε)
    (x : Chains.relativeCohomology Q A n) :
    δ (hPull f A n x) = hPull f B (n+1) (ε x) :=
  natural (P202Specs.RelativeSingularChains.relativeMap sing f) hd he x

lemma right_commutes
    (crossExists : ProductSpec.crossClasses.{u,0,w,u})
    (onOpen : ∀ {P Q : Pair.{w}} {n : ℕ}, IsOpen P.subspace → IsOpen Q.subspace →
      ∀ {δ : RelOp P A B n} {ε : RelOp (prod P Q) A B (n+1)},
      Formula s _ _ _ δ → Formula s _ _ _ ε →
      ∀ {μ : CrossOp P Q A ℤ A n 1} {ν : CrossOp P Q B ℤ B (n+1) 1},
      RepresentsCross P Q (times A) n 1 μ → RepresentsCross P Q (times B) (n+1) 1 ν →
      ∀ x z, ε (μ x z) = ν (δ x) z)
    (X Y : BasedSpace.{w}) (n : ℕ) (z : R Y ℤ 1)
    (δ : RelOp (pt X) A B n) (ε : RelOp (pt (Spaces.smashProduct X Y)) A B (n+1))
    (hd : Formula s _ _ _ δ) (he : Formula s _ _ _ ε)
    (x : R X A n) (y : R (Spaces.smashProduct X Y) A (n+1))
    (h : RightProduct X Y n x z y) : RightProduct X Y (n+1) (δ x) z (ε y) := by
  obtain ⟨μ,b,hm,hb,hy⟩ := h
  have ho := SmashComparison.thick_open X
  have hp := SmashComparison.thick_open Y
  obtain ⟨ν,hn,_⟩ := crossExists (thick X) (thick Y) B ℤ B (times B) (n+1) 1
    (.inl ⟨ho,hp⟩)
  have e (k : ℕ) : (k : ℤ)+1=((k+1 : ℕ) : ℤ) := by simp
  obtain ⟨d₁,h₁,_⟩ := relative s (e n) (thick X)
  obtain ⟨d₂,h₂,_⟩ := relative s (e (n+1)) (prod (thick X) (thick Y))
  obtain ⟨d₃,h₃,_⟩ := relative s (e (n+1)) (fat X Y)
  obtain ⟨d₄,h₄,_⟩ := relative s (e (n+1)) (kFat X Y)
  refine ⟨ν,d₃ b,hn,?_,?_⟩
  · rw [← pull_natural (downProd X Y) h₂ h₃, hb, onOpen ho hp h₁ h₂ hm hn,
      pull_natural (down X) h₁ hd]
  · rw [← pull_natural (collapse X Y) h₄ he,hy,pull_natural (forgetK X Y) h₄ h₃]

lemma bij {P Q : Pair.{w}} (f : P ⟶ Q) (A : Type t) [AddCommGroup A] (n : ℕ)
    (h : isoOnGroups (SmashComparison.F.map f) A) :
    Function.Bijective (hPull f A n) := by
  have := h.2
  let g := homologyMap ((contra A).map (SmashComparison.F.map f).op) (n : ℤ)
  exact ⟨(ModuleCat.mono_iff_injective g).mp inferInstance,
    (ModuleCat.epi_iff_surjective g).mp inferInstance⟩

lemma right_exists (crossExists : ProductSpec.crossClasses.{t,0,w,t})
    (X Y : BasedSpace.{w}) (n : ℕ) (z : R Y ℤ 1)
    (hx : ProductTheorems.basedCW X) (hy : ProductTheorems.basedCW Y)
    (x : R X A n) : ∃! y, RightProduct X Y n x z y := by
  obtain ⟨r,hr⟩ := SmashComparison.retract X hx
  obtain ⟨q,hq⟩ := SmashComparison.retract Y hy
  let U : SmashComparison.Ret X := ⟨r,hr⟩
  let V : SmashComparison.Ret Y := ⟨q,hq⟩
  have hd := bij (downProd X Y) A (n+1)
    (SmashComparison.isoPair _ (SmashComparison.pm U.lift V.lift)
      (SmashComparison.ph U.big V.big) (SmashComparison.ph U.small V.small) A)
  have hc := bij (collapse X Y) A (n+1) (SmashComparison.smashIso U V A)
  obtain ⟨μ,hm,hu⟩ := crossExists (thick X) (thick Y) A ℤ A (times A) n 1
    (.inl ⟨SmashComparison.thick_open X,SmashComparison.thick_open Y⟩)
  obtain ⟨b,hb⟩ := hd.2 (μ (hPull (down X) A n x) (hPull (down Y) ℤ 1 z))
  obtain ⟨y,he⟩ := hc.2 (hPull (forgetK X Y) A (n+1) b)
  refine ⟨y,⟨μ,b,hm,hb,he⟩,?_⟩
  rintro y' ⟨ν,c,hn,hc',he'⟩
  have hν := hu ν hn
  subst ν
  have hcb := hd.1 (hc'.trans hb.symm)
  subst c
  exact hc.1 (he'.trans he.symm)

set_option backward.defeqAttrib.useBackward true
open RelativeLaws (cross_cup restrict_pull)
open P202Specs.RelativeCupProduct (TwoSubspaces)

lemma cross_d (leib : ProductSpec.leibniz.{v,0,w,v})
    {X Y : TopCat.{w}} {n : ℕ} (a : Co X n D) (z : Co Y 1 ℤ) (hz : d z = 0) :
    d (cross (times D) rfl a z) = cross (times D) rfl (d a) z := by
  rw [leib X Y D ℤ D (times D) n 1 a z,hz]
  have e : cross (times D) (show n+(1+1)=n+1+1 from rfl) a (0 : Co Y (1+1) ℤ) = 0 := by
    simp [cross]
  rw [e,smul_zero,add_zero]

/-- Cross a lift with the integral cycle on the sum quotient. Its differential
is the cross of the differential because the right factor is closed. -/
lemma cross_sum
    {P Q : Pair.{w}} {n : ℕ}
    {δ : RelOp P A B n}
    {ε : Op (sumQuotient ℤ (productSubspaces P Q)) A B ((n+1 : ℕ) : ℤ) ((n+2 : ℕ) : ℤ)}
    (hd : Formula s _ _ _ δ) (he : Formula s _ _ _ ε)
    {μ : CrossOp P Q A ℤ A n 1} {ν : CrossOp P Q B ℤ B (n+1) 1}
    (hm : RepresentsCross P Q (times A) n 1 μ) (hn : RepresentsCross P Q (times B) (n+1) 1 ν)
    (x : Chains.relativeCohomology P A n) (z : Chains.relativeCohomology Q ℤ 1) :
    ε (toSum (productSubspaces P Q) A (n+1) (μ x z)) =
      toSum (productSubspaces P Q) B (n+2) (ν (δ x) z) := by
  let T := productSubspaces P Q
  obtain ⟨a,rfl⟩ := RelativeLaws.reps P A n x
  obtain ⟨v,rfl⟩ := RelativeLaws.reps Q ℤ 1 z
  obtain ⟨l,hl⟩ := (hd a).1
  obtain ⟨b,⟨hb,eb⟩,_⟩ := (hd a).2 l hl
  change δ (rClass P A n a) = rClass P B (n+1) b at eb
  obtain ⟨c,hc,ec⟩ := hm a v
  obtain ⟨e,he',ee⟩ := hn b v
  rw [eb,ec,ee]
  let L := relVal P D n l
  let Z := rVal Q ℤ 1 v
  have hL : s.proj.comp L = rVal P A n a :=
    congrArg (fun f => LinearMap.comp f (relCoord P n)) hl
  have hdL : s.inc.comp (rVal P B (n+1) b) = d L :=
    (congrArg (fun f => LinearMap.comp f (relCoord P (n+1))) hb).trans (OrdinaryProducts.rel_d P (A := D) (n := n) l)
  obtain ⟨m,hcm,_⟩ := OrdinaryProducts.sumCup T D ℤ D (times D) n 1 (n+1) rfl
    (pull (firstProjection P.space Q.space) L) (pull (secondProjection P.space Q.space) Z)
    (restrict_pull _ P.subspace L (OrdinaryProducts.rel_restrict P (n := n) l))
    (restrict_pull _ Q.subspace Z (OrdinaryProducts.rel_restrict Q (A := ℤ) (n := 1) _))
  have hm' : m.comp (sumCoord T (n+1)) = cross (times D) rfl L Z :=
    hcm.trans (cross_cup _ _ _ _).symm
  apply computes he c e m
  · apply LinearMap.ext
    intro y
    obtain ⟨r,rfl⟩ := (OrdinaryProducts.sumCoordinates T (n+1)).1 y
    change (s.proj.comp (m.comp (sumCoord T (n+1)))) r = sVal T A (n+1) c r
    rw [hm',cross_coeff,hL,hc]
  · apply LinearMap.ext
    intro y
    obtain ⟨r,rfl⟩ := (OrdinaryProducts.sumCoordinates T (n+2)).1 y
    have hmD : (sumD T (n+1) m).comp (sumCoord T (n+2)) =
        d (m.comp (sumCoord T (n+1))) :=
      LinearMap.ext fun r => congrArg m ((OrdinaryProducts.sumCoordinates T (n+1)).2.2 r)
    change (s.inc.comp (sVal T B (n+2) e)) r =
      ((sumD T (n+1) m).comp (sumCoord T (n+2))) r
    rw [hmD,hm',cross_d OrdinaryProducts.leibniz L Z (RelativeLaws.closed Q v),he',cross_coeff,hdL]

lemma cross_open {P Q : Pair.{w}} {n : ℕ} (hp : IsOpen P.subspace) (hq : IsOpen Q.subspace)
    {δ : RelOp P A B n} {ε : RelOp (prod P Q) A B (n+1)}
    (hd : Formula s _ _ _ δ) (he : Formula s _ _ _ ε)
    {μ : CrossOp P Q A ℤ A n 1} {ν : CrossOp P Q B ℤ B (n+1) 1}
    (hm : RepresentsCross P Q (times A) n 1 μ) (hn : RepresentsCross P Q (times B) (n+1) 1 ν)
    (x : Chains.relativeCohomology P A n) (z : Chains.relativeCohomology Q ℤ 1) :
    ε (μ x z) = ν (δ x) z := by
  let T := productSubspaces P Q
  have ho : T.IsOpen := ⟨hp.preimage continuous_fst,hq.preimage continuous_snd⟩
  have hi := OrdinaryProducts.toSum_iso T B (n+2) (.inl ho)
  obtain ⟨ρ,hr,_⟩ := construct s (show ((n+1 : ℕ) : ℤ)+1=((n+2 : ℕ) : ℤ) by omega)
    (sumQuotient ℤ T)
  apply (ModuleCat.mono_iff_injective (toSum T B (n+2))).mp inferInstance
  exact (natural (sumToUnion ℤ T) hr he (μ x z)).symm.trans
    (cross_sum hd hr hm hn x z)

theorem stability : BocksteinSpec.stability.{u,v,t,w} := by
  intro B D A _ _ _ s X Y n z
  refine ⟨right_exists (A := A) OrdinaryProducts.crossClasses X Y n z, ?_⟩
  apply right_commutes (s := s) OrdinaryProducts.crossClasses _ X Y n z
  intro P Q k hp hq δ ε hd he μ ν hm hn
  exact cross_open hp hq hd he hm hn

end IndexGeometry.TOP05.Bockstein
