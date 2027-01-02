import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionTools
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SubdivisionCones

noncomputable section
namespace IndexGeometry.TOP08.Subdivision
open P202.Cellular P202Specs.Topology P202.Topology
open JointTopology.Homotopy JointTopology.CellComparison JointTopology.CellChains
open KTheoryFoundations.EquivariantPrismChainsSpec (DiskOrientation)
open P202Specs.RelativeSingularChains P202Specs.CellularChains P202Specs.SingularChains
open CategoryTheory DeckSpec SimpleMaps
open scoped MonoidAlgebra
namespace ConeComparison
set_option backward.isDefEq.respectTransparency false
section
variable {G : Type} {C D E : ChainComplex (ModuleCat ℤ) ℕ}
abbrev Act (G : Type) (C : ChainComplex (ModuleCat ℤ) ℕ) :=
  G → ∀ i, C.X i ⟶ C.X i
variable {a : Act G C} {b : Act G D} {c : Act G E}

def Inter (a : Act G C) (b : Act G D) (f : C ⟶ D) :=
  ∀ g i, a g i ≫ f.f i = f.f i ≫ b g i

def Related (a : Act G C) (b : Act G D) (f g : C ⟶ D) :=
  ∃ k : Homotopy f g, ∀ r i j, a r i ≫ k.hom i j = k.hom i j ≫ b r j

variable {f g h : C ⟶ D}
lemma Inter.comp (hf : Inter a b f) {l : D ⟶ E} (hl : Inter b c l) :
    Inter a c (f ≫ l) := by
  intro r i
  simp only [HomologicalComplex.comp_f,← Category.assoc,hf r i]
  rw [Category.assoc,hl,Category.assoc]

lemma Related.trans (p : Related a b f g) (q : Related a b g h) : Related a b f h := by
  obtain ⟨k,hk⟩ := p
  obtain ⟨l,hl⟩ := q
  exact ⟨k.trans l,by intros; simp [Preadditive.comp_add,Preadditive.add_comp,hk,hl]⟩

lemma Related.symm (p : Related a b f g) : Related a b g f := by
  obtain ⟨k,hk⟩ := p
  exact ⟨k.symm,by intros; simp [hk]⟩

lemma Related.post (p : Related a b f g) {l : D ⟶ E} (hl : Inter b c l) :
    Related a c (f ≫ l) (g ≫ l) := by
  obtain ⟨k,hk⟩ := p
  refine ⟨k.compRight l,fun r i j => ?_⟩
  simp only [Homotopy.compRight_hom,← Category.assoc,hk]
  rw [Category.assoc,hl,Category.assoc]

lemma Related.pre {l m : D ⟶ E} (p : Related b c l m) (hf : Inter a b f) :
    Related a c (f ≫ l) (f ≫ m) := by
  obtain ⟨k,hk⟩ := p
  refine ⟨k.compLeft f,fun r i j => ?_⟩
  simp only [Homotopy.compLeft_hom,← Category.assoc,hf r i]
  rw [Category.assoc,hk,Category.assoc]
end

section
variable {G : Type} {C D S T : ChainComplex (ModuleCat ℤ) ℕ}
  {a : Act G C} {b : Act G D} {s : Act G S} {t : Act G T}

lemma cancelMiddle {u : C ⟶ S} {v : S ⟶ C} {w : D ⟶ T} {z : T ⟶ D}
    {l : S ⟶ T} {r : T ⟶ S}
    (hu : Inter a s u) (hv : Inter s a v) (hl : Inter s t l) (hr : Inter t s r)
    (h : l ≫ r = 𝟙 _) (p : Related a a (u ≫ v) (𝟙 _))
    (q : Related t t (z ≫ w) (𝟙 _)) :
    Related a a (((u ≫ l) ≫ z) ≫ ((w ≫ r) ≫ v)) (𝟙 _) := by
  have k := (q.pre (hu.comp hl)).post (hr.comp hv)
  simp only [Category.comp_id,Category.assoc] at k ⊢
  rw [← Category.assoc l r,h,Category.id_comp] at k
  exact k.trans p

lemma inverse {u : C ⟶ S} {v : S ⟶ C} {w : D ⟶ T} {z : T ⟶ D}
    {l : S ⟶ T} {r : T ⟶ S} {f : C ⟶ D}
    (hu : Inter a s u) (hv : Inter s a v) (hw : Inter b t w) (hz : Inter t b z)
    (hl : Inter s t l) (hr : Inter t s r) (h : l ≫ r = 𝟙 _) (j : r ≫ l = 𝟙 _)
    (p : Related a a (u ≫ v) (𝟙 _)) (p' : Related s s (v ≫ u) (𝟙 _))
    (q : Related b b (w ≫ z) (𝟙 _)) (q' : Related t t (z ≫ w) (𝟙 _))
    (k : Related a b ((u ≫ l) ≫ z) f) :
    ∃ g : D ⟶ C, Inter b a g ∧ Related a a (f ≫ g) (𝟙 _) ∧ Related b b (g ≫ f) (𝟙 _) := by
  have hg := (hw.comp hr).comp hv
  exact ⟨_,hg,(k.symm.post hg).trans (cancelMiddle hu hv hl hr h p q'),
    (k.symm.pre hg).trans (cancelMiddle hw hz hr hl j q p')⟩
end

section
variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X]
    [CWStructure Y] [Group G] {A : Subcomplex X} {B : Subcomplex Y}
    (a : Action G A) (b : Action G B)

abbrev cellAct : Act G (CCell A) := leftC a
abbrev singAct : Act G (Sing A) := fun g => (leftS a g).f

set_option maxHeartbeats 1600000 in
lemma cellInverse (p : Comparison a) (q : Comparison b)
    (F : CellularMap X Y) (h : Set.MapsTo F.map A.carrier B.carrier)
    (he : ∀ g x, F.map ((a.act g).map x) = (b.act g).map (F.map x))
    (R : C(Y,X)) (hr : Set.MapsTo R B.carrier A.carrier)
    (l : Function.LeftInverse R F.map) (r : Function.RightInverse R F.map) :
    ∃ (M : CCell A ⟶ CCell B) (N : CCell B ⟶ CCell A),
      (∀ n, M.f n = layerPush A B F h n) ∧ Inter (cellAct b) (cellAct a) N ∧
      Related (cellAct a) (cellAct a) (M ≫ N) (𝟙 _) ∧
      Related (cellAct b) (cellAct b) (N ≫ M) (𝟙 _) := by
  let J : total B ⟶ total A := ⟨TopCat.ofHom R,hr⟩
  let L := relativeFunctor (chainFunctor.{0,0,0} ℤ ℤ)
  have il : Inter (singAct a) (singAct b) (push A B F h) := by
    intro g i
    have eq : onTotal A A (a.act g) (a.stable g) ≫ onTotal A B F h =
        onTotal A B F h ≫ onTotal B B (b.act g) (b.stable g) :=
      PairMap.ext _ _ (by ext x; exact he g x)
    exact congrArg (fun m => m.f i) (show leftS a g ≫ push A B F h =
      push A B F h ≫ leftS b g by unfold leftS push; rw [← Functor.map_comp,eq,Functor.map_comp])
  have ir : Inter (singAct b) (singAct a) (L.map J) := by
    intro g i
    have eq : onTotal B B (b.act g) (b.stable g) ≫ J =
        J ≫ onTotal A A (a.act g) (a.stable g) := by
      apply PairMap.ext
      ext x
      change R ((b.act g).map x) = (a.act g).map (R x)
      apply l.injective
      rw [r,he,r]
    exact congrArg (fun m => m.f i) (show leftS b g ≫ L.map J =
      L.map J ≫ leftS a g by unfold L leftS push; rw [← Functor.map_comp,eq,Functor.map_comp])
  have lr : push A B F h ≫ L.map J = 𝟙 _ := by
    unfold push L
    rw [← Functor.map_comp,show onTotal A B F h ≫ J = 𝟙 _ from
      PairMap.ext _ _ (by ext x; exact l x),CategoryTheory.Functor.map_id]
  have rl : L.map J ≫ push A B F h = 𝟙 _ := by
    unfold push L
    rw [← Functor.map_comp,show J ≫ onTotal A B F h = 𝟙 _ from
      PairMap.ext _ _ (by ext x; exact r x),CategoryTheory.Functor.map_id]
  obtain ⟨M,k,hm,hk⟩ := DeckChains.cellular_factor a b (MonoidHom.id _) F h p q he
  obtain ⟨N,hn,hs⟩ := inverse (a := cellAct a) (b := cellAct b)
    (u := p.e.hom) (v := p.e.inv) (w := q.e.hom) (z := q.e.inv)
    p.forward p.backward q.forward q.backward il ir lr rl
    ⟨_,p.cells⟩ ⟨_,p.singular⟩ ⟨_,q.cells⟩ ⟨_,q.singular⟩ (f := M) ⟨k,hk⟩
  exact ⟨M,N,hm,hn,hs⟩
end

open SimpleMaps.Transport
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] {A : Subcomplex X} {B : Subcomplex Y}
    {b : Z} {U V : Chains (Pi1 Z b)}
section
variable {p : C(X,Z)} {q : C(Y,Z)}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
    {l : Choices p b A} {k : Choices q b B}
    {ω η : ∀ n, DiskOrientation.{0} n}
    {P : Frame p b A ω l} {Q : Frame q b B η k}
    (e : Enumeration P U) (d : Enumeration Q V)

lemma readMap (M : CCell P.B ⟶ CCell Q.B)
    (h : Inter (cellAct P.action) (cellAct Q.action) M) :
    ∃ a : SimpleMaps.Map U V, ∀ (n : ℕ) x,
      a.app n (coord e n x) = coord d n (M.f n x) := by
  choose m hm using fun n => coordLinear e d n n (M.f n) (fun g => h g n)
  let t : ∀ i : ℤ, U.V i →ₗ[ℤ[Pi1 Z b]] V.V i
    | .ofNat n => m n
    | .negSucc _ => 0
  refine ⟨⟨t,?_⟩,hm⟩
  rintro (n|n) y
  · obtain ⟨x,rfl⟩ := (coord e (n+1)).surjective y
    change V.d n (m (n+1) _) = m n (U.d n _)
    rw [hm,coordBoundary,coordBoundary,hm]
    exact congrArg (coord d n) (DeckChains.Sweep.top_boundary M n x)
  · funext i
    have := d.negative (.negSucc n) (by omega)
    have hi := i.isLt
    omega

open KTheoryFoundations.EquivariantPrismChainsSpec
set_option maxHeartbeats 1200000 in
lemma readRetraction (M : CCell P.B ⟶ CCell P.B)
    (h : Related (cellAct P.action) (cellAct P.action) M (𝟙 _))
    (a : SimpleMaps.Map U U)
    (ha : ∀ (n : ℕ) x, a.app n (coord e n x) = coord e n (M.f n x)) :
    Homotopic a (identity U) := by
  obtain ⟨s,hs⟩ := h.symm
  choose m hm using fun n => coordLinear e e n (n+1) (s.hom n (n+1)) (fun g => hs g _ _)
  let t : ∀ i : ℤ, U.V i →ₗ[ℤ[Pi1 Z b]] U.V (i+1)
    | .ofNat n => m n
    | .negSucc _ => 0
  refine ⟨t,?_⟩
  have rel (n : ℕ) : (ComplexShape.down ℕ).Rel (n+1) n := rfl
  rintro (n|n) x
  · obtain ⟨z,rfl⟩ := (coord e (n+1)).surjective x
    have eq := s.comm (n+1)
    rw [dNext_eq _ (rel n),prevD_eq _ (rel (n+1))] at eq
    simp only [CCell,JointTopology.CellChains.complex,ChainComplex.of_d] at eq
    change coord e (n+1) z = a.app (↑(n+1 : ℕ)) _ +
      U.d (↑(n+1 : ℕ)) (m (n+1) _) + m n (U.d n _)
    erw [ha (n+1),hm (n+1),coordBoundary e (n+1),coordBoundary e n,hm n]
    have aux := congrArg (coord e (n+1)) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) z)
    rw [add_comm (_ + _),add_comm (coord e _ _) (coord e _ _),← add_assoc,← map_add,← map_add]
    exact aux
  · cases n with
    | zero =>
      obtain ⟨z,rfl⟩ := (coord e 0).surjective x
      have eq := s.comm 0
      rw [dNext_eq_zero _ _ (by simp),zero_add,prevD_eq _ (rel 0)] at eq
      simp only [CCell,JointTopology.CellChains.complex,ChainComplex.of_d] at eq
      change coord e 0 z = a.app (↑(0 : ℕ)) _ + U.d (↑(0 : ℕ)) (m 0 _) + 0
      erw [add_zero,ha 0,hm 0,coordBoundary e 0]
      rw [add_comm,← map_add]
      exact congrArg (coord e 0) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) z)
    | succ n =>
      funext j
      have := e.negative (Int.negSucc (n+1)+1) (by omega)
      have hj := j.isLt
      omega
end
set_option maxHeartbeats 2400000 in

/-- The cellular inverse need not be induced by a cellular map. Use the inverse
homeomorphism on relative singular chains, then compare equivariantly. -/
theorem liftedEquivalence (f : X ≃ₜ Y) (hab : A.carrier = f ⁻¹' B.carrier)
    (q : C(Y,Z)) (a : SimpleMaps.Map U V)
    (ha : Lifted A B ⟨f,f.continuous⟩ q b a) : SimpleMaps.Equivalence a := by
  obtain ⟨ω,l,k,cP,cQ,P,Q,e,d,F,h,hF,real⟩ := ha
  let p := q.comp (⟨f,f.continuous⟩ : C(X,Y))
  let R : C(DeckSpec.Space q b, DeckSpec.Space p b) :=
    ⟨fun y => ⟨(f.symm y.val.1,y.val.2),by
      change q (f (f.symm y.val.1)) = _
      rw [f.apply_symm_apply]
      exact y.property⟩,by fun_prop⟩
  have hr : Set.MapsTo R Q.B.carrier P.B.carrier := by
    rw [P.carrier,Q.carrier,hab]
    intro y hy
    change f (f.symm y.val.1) ∈ B.carrier
    rwa [f.apply_symm_apply]
  have left : Function.LeftInverse R F.map := by
    intro x
    apply Subtype.ext
    change (f.symm (F.map x).val.1,(F.map x).val.2) = x.val
    rw [hF]
    simp
  have right : Function.RightInverse R F.map := by
    intro y
    apply Subtype.ext
    rw [hF]
    change (f (f.symm y.val.1),y.val.2) = y.val
    simp
  have he (g) (x) : F.map ((P.action.act g).map x) = (Q.action.act g).map (F.map x) := by
    rw [P.acts,Q.acts]
    apply Subtype.ext
    rw [hF]
    change (_,_) = ((F.map x).val.1,HCover.Spec.prepend g (F.map x).val.2)
    rw [hF]
    rfl
  obtain ⟨M,N,hm,hn,h₁,h₂⟩ := cellInverse P.action Q.action P.cmp Q.cmp F h he R hr left right
  obtain ⟨c,hc⟩ := readMap d e N hn
  unfold Realizes at real
  refine ⟨c,readRetraction e _ h₁ _ ?_,readRetraction d _ h₂ _ ?_⟩
  · intro n x
    simp only [SimpleMaps.comp,LinearMap.comp_apply,real,hc,HomologicalComplex.comp_f,hm]
    rfl
  · intro n x
    simp only [SimpleMaps.comp,LinearMap.comp_apply,hc,real,HomologicalComplex.comp_f,hm]
    rfl

theorem liftedCone (f : X ≃ₜ Y) (hab : A.carrier = f ⁻¹' B.carrier)
    (q : C(Y,Z)) (a : SimpleMaps.Map U V)
    (ha : Lifted A B ⟨f,f.continuous⟩ q b a) :
    ∃ K : BasedComplex (Pi1 Z b), Nonempty (Cone a K) :=
  coneExists (liftedEquivalence f hab q a ha)
end ConeComparison

theorem IntegralFiltration.trivialGroup {G : Type} [Group G] [Subsingleton G]
    (K : BasedComplex G) : IntegralFiltration K := by
  refine .integral K (MonoidHom.id _) ⟨fun _ => Equiv.refl _,fun _ _ => 1,?_⟩
  intro i j k
  have hu : Transport.unit (1 : Transport.Weight G) = 1 := rfl
  simp [hu, MonoidAlgebra.mapDomainRingHom_id]

namespace IntegralFiltration
open SimpleMaps.Transport
variable {G : Type} [Group G]

private lemma onRows {n m : ℕ} (D : (Fin n → ℤ[G]) →ₗ[ℤ[G]] (Fin m → ℤ[G]))
    (x : Fin n → ℤ[G]) (k : Fin m) :
    D x k = ∑ j, x j * D (Pi.single j 1) k := by
  have h : ∑ j, x j • (Pi.single j 1 : Fin n → ℤ[G]) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [← h,map_sum,Finset.sum_apply]
  simp

/- An exact block descends to integral chains when coherent signed choices
of lifts make every entry integral. Augmentation retracts the inclusion,
so a primitive upstairs yields an integral primitive. -/
set_option maxHeartbeats 1200000 in
theorem ofEntries (K : BasedComplex G) (w : ∀ i, Fin (K.r i) → Weight G)
    (h : ∀ i j k, ∃ z : ℤ[Unit],
      Transport.unit (w (i+1) j) * K.d i (Pi.single j 1) k =
        MonoidAlgebra.mapDomainRingHom ℤ (1 : Unit →* G) z * Transport.unit (w i k)) :
    IntegralFiltration K := by
  choose z hz using h
  let ι := MonoidAlgebra.mapDomainRingHom ℤ (1 : Unit →* G)
  let ε := MonoidAlgebra.mapDomainRingHom ℤ (1 : G →* Unit)
  have split (x) : ε (ι x) = x := by
    change (ε.comp ι) x = _
    unfold ε ι
    rw [← MonoidAlgebra.mapDomainRingHom_comp,
      show (1 : G →* Unit).comp (1 : Unit →* G) = MonoidHom.id _ from Subsingleton.elim _ _,
      MonoidAlgebra.mapDomainRingHom_id]
    rfl
  let V := fun i => Fin (K.r i) → ℤ[Unit]
  let d : ∀ i, V (i+1) →ₗ[ℤ[Unit]] V i := fun i =>
    LinearMap.pi fun k => ∑ j, (LinearMap.proj j : V (i+1) →ₗ[ℤ[Unit]] ℤ[Unit]).smulRight (z i j k)
  have hd (i) (x : V (i+1)) k : d i x k = ∑ j, x j * z i j k := by
    change (∑ j, (LinearMap.proj j : V (i+1) →ₗ[ℤ[Unit]] ℤ[Unit]).smulRight (z i j k)) x = _
    simp [LinearMap.sum_apply]
  let up (i) (x : V i) : K.V i := fun j => ι (x j) * Transport.unit (w i j)
  let down (i) (y : K.V i) : V i := fun j => ε (y j * Transport.unit (w i j)⁻¹)
  have retract (i) (x : V i) : down i (up i x) = x := by
    funext j
    simp only [down,up,mul_assoc,timesInv,mul_one,split]
  have lift (i) (x : V (i+1)) : K.d i (up (i+1) x) = up i (d i x) := by
    funext k
    rw [onRows]
    simp only [up,hd,map_sum,map_mul,Finset.sum_mul,mul_assoc,hz,ι]
  have lower (i) (y : K.V (i+1)) : d i (down (i+1) y) = down i (K.d i y) := by
    funext k
    rw [hd]
    change _ = ε (K.d i y k * _)
    rw [onRows,Finset.sum_mul,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have inv : Transport.unit (w (i+1) j)⁻¹ * Transport.unit (w (i+1) j) = 1 := by
      simpa only [inv_inv] using timesInv (w (i+1) j)⁻¹
    change ε (_ * _) * z i j k = _
    conv => lhs; rw [← split (z i j k),← map_mul]
    congr 1
    have e := congrArg (fun t => Transport.unit (w (i+1) j)⁻¹ * t * Transport.unit (w i k)⁻¹)
      (hz i j k)
    simp only [← mul_assoc,inv,one_mul] at e
    rw [mul_assoc _ (Transport.unit (w i k)),timesInv,mul_one] at e
    rw [mul_assoc,mul_assoc,← e]
  have ex (i) : LinearMap.ker (d i) = LinearMap.range (d (i+1)) := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    constructor
    · intro hx
      have mem : up (i+1) x ∈ LinearMap.range (K.d (i+1)) := by
        rw [← K.exactAt,LinearMap.mem_ker,lift,hx]
        funext j
        change ι 0 * _ = 0
        rw [map_zero,zero_mul]
      obtain ⟨y,hy⟩ := mem
      exact ⟨down _ y,by rw [lower,hy,retract]⟩
    · rintro ⟨y,rfl⟩
      have mem : K.d (i+1) (up _ y) ∈ LinearMap.ker (K.d i) := by
        rw [K.exactAt]
        exact ⟨_,rfl⟩
      rw [LinearMap.mem_ker,lift,lift] at mem
      rw [← retract i (d i (d (i+1) y)),mem]
      funext j
      change ε (0 * _) = 0
      rw [zero_mul,map_zero]
  refine .integral (BasedComplex.ofBounded K.r K.bounded d ex) 1
    ⟨fun _ => Equiv.refl _,w,?_⟩
  intro i j k
  change Fin (K.r (i+1)) at j
  change Fin (K.r i) at k
  change Transport.unit _ * K.d i (Pi.single j 1) k = ι (d i (Pi.single j 1) k) * _
  erw [hd i (Pi.single j 1) k]
  simpa [Pi.single_apply,ι] using hz i j k
end IntegralFiltration

open private Double.stdStack from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
namespace IntegralFiltration
open BasedComplex SimpleMaps.Transport
variable {G : Type} [Group G]

private lemma dd (T : BasedComplex G) (i) (x) : T.d i (T.d (i+1) x) = 0 := by
  rw [← LinearMap.mem_ker,T.exactAt]
  exact ⟨_,rfl⟩

/-- Remove a block of generators. Exactness of the remaining quotient and the
full complex implies exactness of the block, even for nonzero off-diagonal terms. -/
theorem peel (T B : BasedComplex G) (hb : IntegralFiltration B)
    (r : ℤ → ℕ) (σ : ∀ i, (Fin (r i) ⊕ Fin (B.r i)) ≃ Fin (T.r i))
    (e : ∀ i, ((Fin (r i) → ℤ[G]) × B.V i) ≃ₗ[ℤ[G]] T.V i)
    (left : ∀ i j, e i (Pi.single j 1,0) = Pi.single (σ i (.inl j)) 1)
    (right : ∀ i j, e i (0,Pi.single j 1) = Pi.single (σ i (.inr j)) 1)
    (cq : ∀ i x, B.d i ((e (i+1)).symm x).2 = ((e i).symm (T.d i x)).2)
    (w : ∀ i, Fin (r i) → Weight G)
    (hi : ∀ i j k, ∃ z : ℤ[Unit], Transport.unit (w (i+1) j) *
      T.d i (Pi.single (σ (i+1) (.inl j)) 1) (σ i (.inl k)) =
        MonoidAlgebra.mapDomainRingHom ℤ (1 : Unit →* G) z * Transport.unit (w i k)) :
    IntegralFiltration T := by
  let V := fun i => Fin (r i) → ℤ[G]
  let inc : ∀ i, V i →ₗ[ℤ[G]] T.V i := fun i => (e i).toLinearMap ∘ₗ LinearMap.inl _ _ _
  let ret : ∀ i, T.V i →ₗ[ℤ[G]] V i := fun i => LinearMap.fst _ _ _ ∘ₗ (e i).symm.toLinearMap
  let d := fun i => ret i ∘ₗ T.d i ∘ₗ inc (i+1)
  have inj (i) : Function.Injective (inc i) := by
    intro x y h
    exact congrArg Prod.fst ((e i).injective h)
  have recover (i) (x : T.V i) (h : ((e i).symm x).2 = 0) : inc i (ret i x) = x := by
    change e i (((e i).symm x).1,0) = _
    rw [← h,Prod.mk.eta,LinearEquiv.apply_symm_apply]
  have ci (i) (x) : T.d i (inc (i+1) x) = inc i (d i x) := by
    symm
    change inc i (ret i (T.d i (inc (i+1) x))) = _
    apply recover
    rw [← cq]
    simp [inc]
  have ex (i) : LinearMap.ker (d i) = LinearMap.range (d (i+1)) := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    constructor
    · intro hx
      have mem : inc (i+1) x ∈ LinearMap.range (T.d (i+1)) := by
        rw [← T.exactAt,LinearMap.mem_ker,ci,hx,map_zero]
      obtain ⟨y,hy⟩ := mem
      have cycle : ((e (i+1+1)).symm y).2 ∈ LinearMap.range (B.d (i+1+1)) := by
        rw [← B.exactAt,LinearMap.mem_ker,cq,hy]
        simp [inc]
      obtain ⟨z,hz⟩ := cycle
      let u := y - T.d (i+1+1) (e (i+1+1+1) (0,z))
      have hu : ((e (i+1+1)).symm u).2 = 0 := by
        unfold u
        rw [map_sub,Prod.snd_sub,← cq,LinearEquiv.symm_apply_apply,hz,sub_self]
      refine ⟨ret _ u,inj _ ?_⟩
      rw [← ci,recover _ _ hu]
      unfold u
      rw [map_sub,dd,sub_zero,hy]
    · rintro ⟨y,rfl⟩
      apply inj i
      rw [← ci,← ci,dd,map_zero]
  have bound : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → r i = 0 := by
    obtain ⟨l,h,c⟩ := T.bounded
    refine ⟨l,h,fun i hi => ?_⟩
    have eq := Fintype.card_congr (σ i)
    simp [c i hi] at eq
    omega
  let A := ofBounded r bound d ex
  let E : Extension A T B := {
    incl := inc
    ret := ret
    sec := fun i => (e i).toLinearMap ∘ₗ LinearMap.inr _ _ _
    quot := fun i => LinearMap.snd _ _ _ ∘ₗ (e i).symm.toLinearMap
    ci := ci
    cq := cq
    ri := by intro i x; change ((e i).symm (e i (x,0))).1 = x; rw [LinearEquiv.symm_apply_apply] <;> rfl
    qi := by intro i x; change ((e i).symm (e i (x,0))).2 = 0; simp
    qs := by simp
    rs := by intro i x; change ((e i).symm (e i (0,x))).1 = 0; simp
    decomp := by
      intro i x
      change e i (((e i).symm x).1,0) + e i (0,((e i).symm x).2) = x
      simp [← map_add] }
  refine .extension E (Double.stdStack E.incl E.sec (fun i => ⟨σ i,left i,right i⟩)) ?_ hb
  apply ofEntries A w
  intro i j k
  change Fin (r (i+1)) at j
  change Fin (r i) at k
  have eval (x : V i) : inc i x (σ i (.inl k)) = x k := by
    rw [onRows]
    change (∑ l, x l * e i (Pi.single l 1,0) (σ i (.inl k))) = _
    rw [Finset.sum_eq_single k]
    · rw [left,Pi.single_eq_same,mul_one]
    · intro l _ hl
      rw [left,Pi.single_eq_of_ne (fun hh => hl (Sum.inl.inj ((σ i).injective hh).symm)),mul_zero]
    · simp
  change ∃ z : ℤ[Unit], _ * d i (Pi.single j 1) k = _
  have E₁ := eval (d i (Pi.single j 1))
  rw [← ci,show inc (i+1) (Pi.single j 1) = _ from left (i+1) j] at E₁
  erw [← E₁]
  exact hi i j k
end IntegralFiltration
open private perturb from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionTools
open Set Structures
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {P : Tri X} {Q : Tri Y} {f : X ≃ₜ Y}

private lemma zeroAcross {V W : Type} {s : Finset V}
    (a : (V → ℝ) →ᵃ[ℝ] (W → ℝ)) (hn : ∀ z ∈ faceSet s, ∀ i, 0 ≤ a z i)
    {x y : V → ℝ} (hx : x ∈ faceSet s) (px : ∀ j ∈ s, 0 < x j)
    (hy : y ∈ faceSet s) (i : W) (h : a x i = 0) : a y i = 0 := by
  have hs : ∀ j, j ∉ s → (y-x) j = 0 := fun j hj => by
    simp [hx.2.1 j hj,hy.2.1 j hj]
  obtain ⟨r,hr,_,hm⟩ := perturb hx px (y-x) hs (by
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,hx.2.2,hy.2.2,sub_self])
  have e : a ((-r) • (y-x) + x) = a.linear ((-r) • (y-x)) + a x := a.map_vadd _ _
  have h' := hn _ hm i
  have sub : a.linear (y-x) = a y - a x := a.linear_apply_vsub y x
  rw [e,map_smul,sub,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,h,smul_eq_mul] at h'
  nlinarith [hn y hy i]

theorem Refines.sameCarrier (h : Refines P Q f) {m n : ℕ} {c : Cell X m} {j : Cell Y n}
    {x y : Y} (hx : x ∈ openCell Y n j) (hy : y ∈ openCell Y n j)
    (hc : f.symm x ∈ openCell X m c) : f.symm y ∈ openCell X m c := by
  classical
  rw [Q.interiors] at hx hy
  rw [P.interiors] at hc ⊢
  let s := (Q.cells n j).val
  have hs := (Q.cells n j).property.1
  obtain ⟨t,_,a,ha⟩ := h s hs
  have hn (z) (hz : z ∈ faceSet s) : ∀ i, 0 ≤ a z i := by
    let p : ↥(realization Q.K) := ⟨z,mem_iUnion₂.mpr ⟨s,hs,hz⟩⟩
    have e := ha (Q.h p) (by rw [Q.h.symm_apply_apply]; exact hz)
    rw [Q.h.symm_apply_apply] at e
    change ∀ i, 0 ≤ a p.val i
    rw [e.2]
    exact e.1.1
  have eq (i) : (P.h.symm (f.symm x)).val i = 0 ↔ (P.h.symm (f.symm y)).val i = 0 := by
    rw [← (ha x hx.1).2,← (ha y hy.1).2]
    exact ⟨zeroAcross a hn hx.1 hx.2 hy.1 i,zeroAcross a hn hy.1 hy.2 hx.1 i⟩
  have ht := (ha y hy.1).1
  let u := (P.cells m c).val
  have vanish (i) (hi : i ∉ u) := (eq i).mp (hc.1.2.1 i hi)
  refine ⟨⟨ht.1,vanish,?_⟩,fun i hi =>
    lt_of_le_of_ne (ht.1 i) (fun e => (hc.2 i hi).ne' ((eq i).mpr e.symm))⟩
  exact (Finset.sum_subset (Finset.subset_union_left : u ⊆ u ∪ t)
    (fun i _ hi => vanish i hi)).trans ((Finset.sum_subset Finset.subset_union_right
      (fun i _ hi => ht.2.1 i hi)).symm.trans ht.2.2)

theorem Refines.subcomplex (h : Refines P Q f) (A : Subcomplex X) :
    ∃ B : Subcomplex Y, A.carrier = f ⁻¹' B.carrier := by
  obtain ⟨B,hB⟩ := carrierOfCells (f.symm ⁻¹' A.carrier)
    ((subcomplexClosed A).preimage f.symm.continuous) (by
      rintro n j ⟨x,hx,hc⟩ y hy
      obtain ⟨m,c,hm⟩ := mem_iUnion₂.mp (show f.symm x ∈ A.carrier from hc)
      exact mem_iUnion₂.mpr ⟨m,c,h.sameCarrier hx hy hm⟩)
  exact ⟨B,by rw [hB]; ext; simp⟩

open private disk_cases from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures

/-- Induct from the empty relative complex by removing one old open cell
together with all its subdivision cells. -/
theorem Refines.relativeInduction (h : Refines P Q f)
    (R : Subcomplex X → Subcomplex Y → Prop)
    (base : ∀ (A : Subcomplex X) (B : Subcomplex Y), A.carrier = univ → B.carrier = univ → R A B)
    (step : ∀ (A : Subcomplex X) (B : Subcomplex Y), A.carrier = f ⁻¹' B.carrier →
      ∀ n (c : RelCell A n), skeletonLT X n ⊆ A.carrier →
      ∀ C : Subcomplex X, C.carrier = A.carrier ∪ openCell X n c.val →
      ∀ D : Subcomplex Y, C.carrier = f ⁻¹' D.carrier → R C D → R A B)
    (A : Subcomplex X) (B : Subcomplex Y) (hab : A.carrier = f ⁻¹' B.carrier) :
    R A B := by
  classical
  letI := P.finiteCells
  let missing (E : Subcomplex X) := {j : Σ n, Cell X n | j.2 ∉ E.cells j.1}
  suffices ∀ k : ℕ, ∀ A : Subcomplex X, (missing A).ncard = k →
      ∀ B : Subcomplex Y, A.carrier = f ⁻¹' B.carrier → R A B from this _ A rfl B hab
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hk B hab
    by_cases ex : ∃ n, ∃ c : Cell X n, c ∉ A.cells n
    · let n := Nat.find ex
      obtain ⟨c,hc⟩ := Nat.find_spec ex
      have sk : skeletonLT X n ⊆ A.carrier := by
        intro x hx
        obtain ⟨m,hm,hx⟩ := mem_iUnion₂.mp hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        have hj' : j ∈ A.cells m := by
          by_contra bad
          exact Nat.find_min ex hm ⟨j,bad⟩
        exact mem_iUnion₂.mpr ⟨m,⟨j,hj'⟩,hj⟩
      have cl : IsClosed (A.carrier ∪ openCell X n c) := by
        have eq : A.carrier ∪ openCell X n c = A.carrier ∪ closure (openCell X n c) := by
          apply Subset.antisymm (union_subset_union (Subset.refl _) subset_closure)
          rw [closureOpenCell]
          apply union_subset subset_union_left
          rintro x ⟨z,rfl⟩
          rcases disk_cases n z with ⟨u,rfl⟩|⟨u,rfl⟩
          · exact Or.inr ⟨u,rfl⟩
          · exact Or.inl (sk (CWStructure.boundary_lands n c (mem_univ u)))
        rw [eq]
        exact (subcomplexClosed A).union isClosed_closure
      obtain ⟨C,hC⟩ := carrierOfCells _ cl (by
        rintro m j ⟨x,⟨u,rfl⟩,hx⟩ y ⟨v,rfl⟩
        rcases hx with hx|hx
        · exact Or.inl ((DeckChains.cell_mem A j v).mp ((DeckChains.cell_mem A j u).mpr hx))
        · have eq : (⟨m,j⟩ : Σ l, Cell X l) = ⟨n,c⟩ :=
            CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _
              ⟨u,rfl⟩ hx
          cases eq
          exact Or.inr ⟨v,rfl⟩)
      obtain ⟨D,hD⟩ := h.subcomplex C
      refine step A B hab n ⟨c,hc⟩ sk C hC D hD (ih _ ?_ C rfl D hD)
      rw [← hk]
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      constructor
      · rintro ⟨m,j⟩ hj hj'
        let z : OpenDisk m := ⟨0,by simp⟩
        apply hj
        apply (DeckChains.cell_mem C j z).mpr
        rw [hC]
        exact Or.inl ((DeckChains.cell_mem A j z).mp hj')
      · intro sub
        have hn := sub (show (⟨n,c⟩ : Σ l, Cell X l) ∈ missing A from hc)
        let z : OpenDisk n := ⟨0,by simp⟩
        apply hn
        apply (DeckChains.cell_mem C c z).mpr
        rw [hC]
        exact Or.inr ⟨z,rfl⟩
    · push Not at ex
      have ha : A.carrier = univ := by
        apply eq_univ_of_forall
        intro x
        obtain ⟨m,j,hj⟩ := mem_iUnion₂.mp
          (show x ∈ ⋃ m, ⋃ j, openCell X m j by rw [CWStructure.cover]; trivial)
        exact mem_iUnion₂.mpr ⟨m,⟨j,ex m j⟩,hj⟩
      apply base A B ha
      apply eq_univ_of_forall
      intro y
      obtain ⟨x,rfl⟩ := f.surjective y
      exact (show x ∈ f ⁻¹' B.carrier by rw [← hab,ha]; trivial)

namespace ConeComparison
variable {Z : Type} [TopologicalSpace Z] {b : Z} {U V : Chains (Pi1 Z b)}

private lemma noIndex {q : C(X,Z)} [CWStructure (DeckSpec.Space q b)]
    {A : Subcomplex X} {l : Choices q b A} {ω : ∀ n, DiskOrientation.{0} n}
    {S : Frame q b A ω l} (e : Enumeration S U) (ha : A.carrier = univ)
    (i : ℤ) (j : Fin (U.r i)) : False := by
  cases i with
  | negSucc m =>
    have := e.negative (Int.negSucc m) (by omega)
    have hj := j.isLt
    omega
  | ofNat n =>
    let c := e.index n j
    exact c.property ((DeckChains.cell_mem A c.val ⟨0,by simp⟩).mpr (by rw [ha]; trivial))

theorem fullPair {A : Subcomplex X} {B : Subcomplex Y} (hab : A.carrier = f ⁻¹' B.carrier)
    (ha : A.carrier = univ) (hb : B.carrier = univ) (q : C(Y,Z)) (a : SimpleMaps.Map U V)
    (h : Lifted A B ⟨f,f.continuous⟩ q b a) :
    ∃ K : BasedComplex (Pi1 Z b), Nonempty (Cone a K) ∧ IntegralFiltration K := by
  obtain ⟨K,⟨c⟩⟩ := liftedCone f hab q a h
  obtain ⟨ω,l,k,cP,cQ,S,T,e,d,_⟩ := h
  refine ⟨K,⟨c⟩,IntegralFiltration.ofEntries K (fun _ _ => 1) ?_⟩
  intro i j
  obtain ⟨σ,_⟩ := c.basis i
  exact False.elim (Sum.elim (noIndex d hb _) (noIndex e ha _) (σ.symm j))

theorem trivialCover {A : Subcomplex X} {B : Subcomplex Y} (hab : A.carrier = f ⁻¹' B.carrier)
    [Subsingleton (Pi1 Z b)] (q : C(Y,Z)) (a : SimpleMaps.Map U V)
    (h : Lifted A B ⟨f,f.continuous⟩ q b a) :
    ∃ K : BasedComplex (Pi1 Z b), Nonempty (Cone a K) ∧ IntegralFiltration K := by
  obtain ⟨K,hK⟩ := liftedCone f hab q a h
  exact ⟨K,hK,IntegralFiltration.trivialGroup K⟩
end ConeComparison

namespace SingleSheet
variable {E : Type} [TopologicalSpace E] [CWStructure E] {p : E → Y}
  {A : Subcomplex X} {B : Subcomplex Y} {D : Subcomplex E}
  {n : ℕ} {c : RelCell A n}

lemma inside (hab : A.carrier = f ⁻¹' B.carrier)
    (hd : D.carrier = p ⁻¹' B.carrier) (sk : skeletonLT X n ⊆ A.carrier)
    (l : C(Disk n,E)) (hl : ∀ z, p (l z) = f (characteristic X n c.val z))
    {x : E} (hx : x ∈ range l) (out : x ∉ D.carrier) :
    ∃ u : OpenDisk n, l (interiorInclusion n u) = x := by
  obtain ⟨z,rfl⟩ := hx
  rcases disk_cases n z with ⟨u,rfl⟩|⟨u,rfl⟩
  · exact ⟨u,rfl⟩
  · exfalso
    apply out
    rw [hd,mem_preimage,hl]
    have h := sk (CWStructure.boundary_lands n c.val (mem_univ u))
    rw [hab] at h
    exact h

lemma injective (hab : A.carrier = f ⁻¹' B.carrier)
    (hd : D.carrier = p ⁻¹' B.carrier) (sk : skeletonLT X n ⊆ A.carrier)
    (l : C(Disk n,E)) (hl : ∀ z, p (l z) = f (characteristic X n c.val z)) :
    InjOn p (range l \ D.carrier) := by
  rintro x ⟨hx,ox⟩ y ⟨hy,oy⟩ eq
  obtain ⟨u,rfl⟩ := inside hab hd sk l hl hx ox
  obtain ⟨v,rfl⟩ := inside hab hd sk l hl hy oy
  rw [hl,hl] at eq
  rw [(CWStructure.interior_embedding n c.val).injective (f.injective eq)]

set_option maxHeartbeats 1200000 in
theorem subcomplex (h : Refines P Q f) (hab : A.carrier = f ⁻¹' B.carrier)
    (hd : D.carrier = p ⁻¹' B.carrier) (sk : skeletonLT X n ⊆ A.carrier)
    (l : C(Disk n,E)) (hl : ∀ z, p (l z) = f (characteristic X n c.val z))
    (hp : IsCoveringMap p)
    (cells : ∀ m (j : Cell E m), ∃ i : Cell Y m, MapsTo p (openCell E m j) (openCell Y m i)) :
    ∃ S : Subcomplex E, S.carrier = D.carrier ∪ range l := by
  letI : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  apply carrierOfCells _ ((subcomplexClosed D).union (isCompact_range l.continuous).isClosed)
  rintro m j ⟨x,hx,hxl⟩
  by_cases ox : x ∈ D.carrier
  · obtain ⟨u,rfl⟩ := hx
    rintro _ ⟨v,rfl⟩
    exact Or.inl ((DeckChains.cell_mem D j v).mp ((DeckChains.cell_mem D j u).mpr ox))
  obtain ⟨u,hu⟩ := inside hab hd sk l hl (hxl.resolve_left ox) ox
  obtain ⟨i,hi⟩ := cells m j
  have hu' : interiorMap X n c.val u = f.symm (p x) := by
    rw [← hu,hl,f.symm_apply_apply]
    rfl
  let W := ↥(openCell E m j)
  have all (y : W) : f.symm (p y.val) ∈ openCell X n c.val :=
    h.sameCarrier (hi hx) (hi y.property) ⟨u,hu'⟩
  choose t ht using all
  have ct : Continuous t := by
    apply (CWStructure.interior_embedding n c.val).continuous_iff.mpr
    rw [show interiorMap X n c.val ∘ t = fun y => f.symm (p y.val) from funext ht]
    exact f.symm.continuous.comp (hp.continuous.comp continuous_subtype_val)
  have cin : Continuous (interiorInclusion n) := continuous_subtype_val.subtype_mk _
  let s : W → E := fun y => l (interiorInclusion n (t y))
  haveI : PreconnectedSpace W := openCellConnected m j
  have eq : s = (Subtype.val : W → E) := by
    apply hp.eq_of_comp_eq (l.continuous.comp (cin.comp ct)) continuous_subtype_val _ ⟨x,hx⟩
    · have et : t ⟨x,hx⟩ = u := (CWStructure.interior_embedding n c.val).injective
        ((ht _).trans hu'.symm)
      change l (interiorInclusion n (t ⟨x,hx⟩)) = x
      rw [et,hu]
    · funext y
      change p (l _) = p y.val
      rw [hl]
      exact (congrArg f (ht y)).trans (f.apply_symm_apply _)
  exact fun y hy => Or.inr ⟨_,congrFun eq ⟨y,hy⟩⟩
end SingleSheet

namespace SingleSheet
open JointTopology.CellQuotients
open SimpleMaps.Transport
set_option backward.isDefEq.respectTransparency false
variable {Z : Type} [TopologicalSpace Z] {b : Z} {q : C(Y,Z)}
    [CWStructure (DeckSpec.Space q b)] {B : Subcomplex Y}
    {l : Choices q b B} {ω : ∀ n, DiskOrientation.{0} n}
    (T : Frame q b B ω l)

theorem translated (n : ℕ) (c : RelCell B n) (g : Pi1 Z b) :
    T.coord n (diskClass T.B n (T.idx n ⟨c,DeckChains.translate (l n c) g⟩) (ω n)) =
      Finsupp.single c (MonoidAlgebra.single g 1) := by
  have h := DeckChains.push_disk T.B T.B (T.action.act g) (T.action.stable g)
    (T.idx n ⟨c,l n c⟩) (T.idx n ⟨c,DeckChains.translate (l n c) g⟩)
    (fun z => by rw [T.acts,T.chart,T.chart]; rfl) (ω n)
  rw [← h]
  change T.coord n (leftC T.action g n _) = _
  rw [T.equivariant]
  have gen : T.coord n (diskClass T.B n (T.idx n ⟨c,l n c⟩) (ω n)) =
      Finsupp.single c 1 := T.gen n c
  rw [gen,Finsupp.smul_single,smul_eq_mul,mul_one]

private lemma basisSpan {M I : Type} [AddCommGroup M] [h : Module ℤ M]
    (d : Module.Basis I ℤ M) (y : M) : y ∈ AddSubgroup.closure (range d) := by
  have eq : h = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  subst h
  rw [← Submodule.span_int_eq_addSubgroupClosure,d.span_eq]
  trivial

/- If a subcomplex meets at most one translate of each relative generator,

the kernel of passage to that subcomplex has integral coefficients in those lifts. -/
set_option maxHeartbeats 1800000 in
theorem support (hp : P202Specs.Topology.Covering
      (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))))
    (S : Subcomplex (DeckSpec.Space q b)) (h : T.B.carrier ⊆ S.carrier)
    (n : ℕ) (w : RelCell B n → Pi1 Z b)
    (selected : ∀ c g, (T.idx n ⟨c,DeckChains.translate (l n c) g⟩).val ∈ S.cells n → g = w c)
    (x : group T.B ℤ ℤ n)
    (hx : layerPush T.B S (CellularMap.id _) h n x = 0) (c : RelCell B n) :
    ∃ z : ℤ[Unit], T.coord n x c = MonoidAlgebra.mapDomainRingHom ℤ
      (1 : Unit →* Pi1 Z b) z * Transport.unit (1,w c) := by
  classical
  letI := KTheoryFoundations.RelativeObstructionStages.subcomplexCWStructure S
  obtain ⟨D,_,i,p,_,hp',data⟩ := DeckChains.triples.{0,0} T.B S h
  obtain ⟨E,_,pr,_,basis,_⟩ := data n (ω n)
  obtain ⟨⟨y,v⟩,rfl⟩ := E.surjective x
  have hv : v = 0 := by
    rw [← hp'] at hx
    exact (pr (y,v)).symm.trans hx
  subst v
  clear hx
  obtain ⟨d,hd⟩ := DeckChains.diskBasis D n (ω n)
  let u := Transport.unit (1,w c)
  have result : ∃ z : ℤ, T.coord n (E (y,0)) c = z • u := by
    have hc := basisSpan d y
    induction hc using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨k,rfl⟩ := hy
      obtain ⟨j,hj,he⟩ := basis k
      have mem : j.val ∈ S.cells n := hj.symm ▸ (show S.cells n from k.val).property
      rw [hd,he]
      obtain ⟨⟨a,r⟩,rfl⟩ := (T.idx n).surjective j
      obtain ⟨g,rfl⟩ := (DeckChains.translate_bijective hp (l n a)).surjective r
      rw [translated]
      by_cases eq : a = c
      · subst a
        exact ⟨1,by rw [one_smul,Finsupp.single_eq_same,selected c g mem]; rfl⟩
      · exact ⟨0,by rw [zero_smul,Finsupp.single_eq_of_ne (Ne.symm eq)]⟩
    | zero => exact ⟨0,by rw [show ((0 : group D ℤ ℤ n),(0 : group S ℤ ℤ n)) = 0 from rfl,map_zero,map_zero,zero_smul]; rfl⟩
    | add y v _ _ hy hv =>
      obtain ⟨a,ha⟩ := hy
      obtain ⟨b,hb⟩ := hv
      refine ⟨a+b,?_⟩
      rw [show (y+v,(0 : group S ℤ ℤ n)) = (y,0) + (v,0) by simp,map_add,map_add,Finsupp.add_apply,ha,hb,add_smul]
    | neg y _ hy =>
      obtain ⟨z,hz⟩ := hy
      refine ⟨-z,?_⟩
      rw [show (-y,(0 : group S ℤ ℤ n)) = -(y,0) by simp,map_neg,map_neg,Finsupp.neg_apply,hz,neg_smul]
  obtain ⟨z,hz⟩ := result
  exact ⟨z,by rw [hz,map_intCast,← zsmul_eq_mul]⟩

lemma chooseWeights (S : Subcomplex (DeckSpec.Space q b))
    (inj : InjOn (DeckSpec.projection q b) (S.carrier \ T.B.carrier)) (n : ℕ) :
    ∃ w : RelCell B n → Pi1 Z b, ∀ c g,
      (T.idx n ⟨c,DeckChains.translate (l n c) g⟩).val ∈ S.cells n → g = w c := by
  classical
  suffices ∀ c : RelCell B n, ∃ r : Pi1 Z b, ∀ g,
      (T.idx n ⟨c,DeckChains.translate (l n c) g⟩).val ∈ S.cells n → g = r by
    exact Classical.skolem.mp this
  intro c
  let j (g) := T.idx n ⟨c,DeckChains.translate (l n c) g⟩
  by_cases he : ∃ g, (j g).val ∈ S.cells n
  · obtain ⟨g,hg⟩ := he
    refine ⟨g,fun r hr => ?_⟩
    let z : OpenDisk n := ⟨0,by simp⟩
    let x := (l n c).val (interiorInclusion n z)
    have mem (t) (ht : (j t).val ∈ S.cells n) : DeckSpec.move t x ∈ S.carrier \ T.B.carrier := by
      have e : interiorMap _ n (j t).val z = DeckSpec.move t x := by
        unfold interiorMap j
        rw [Function.comp_apply,T.chart]
        rfl
      rw [← e]
      exact ⟨(DeckChains.cell_mem S _ z).mp ht,
        mt (DeckChains.cell_mem T.B _ z).mpr (j t).property⟩
    have eq := inj (mem r hr) (mem g hg) rfl
    exact (HCover.simplyTransitive x.val.2 (HCover.Spec.prepend g x.val.2) rfl).unique
      (congrArg (fun y => y.val.2) eq) rfl
  · exact ⟨1,fun g hg => (he ⟨g,hg⟩).elim⟩

lemma selectedOfImage (S : Subcomplex (DeckSpec.Space q b)) (n : ℕ)
    (w : RelCell B n → Pi1 Z b)
    (selected : ∀ c g, (T.idx n ⟨c,DeckChains.translate (l n c) g⟩).val ∈ S.cells n → g = w c)
    (c : RelCell B n) (z : OpenDisk n)
    (hz : interiorMap Y n c.val z ∈ DeckSpec.projection q b '' S.carrier) :
    (T.idx n ⟨c,DeckChains.translate (l n c) (w c)⟩).val ∈ S.cells n := by
  obtain ⟨y,hy,eq⟩ := hz
  let x := (l n c).val (interiorInclusion n z)
  have hx : x.val.1 = y.val.1 := ((l n c).property _).trans eq.symm
  obtain ⟨g,hg,_⟩ := HCover.simplyTransitive x.val.2 y.val.2
    (x.property.symm.trans ((congrArg q hx).trans y.property))
  have hm : (T.idx n ⟨c,DeckChains.translate (l n c) g⟩).val ∈ S.cells n := by
    apply (DeckChains.cell_mem _ _ z).mpr
    unfold interiorMap
    rw [Function.comp_apply,T.chart]
    change DeckSpec.move g x ∈ S.carrier
    exact (show DeckSpec.move g x = y from Subtype.ext (Prod.ext hx hg)).symm ▸ hy
  rw [← selected c g hm]
  exact hm
end SingleSheet

namespace SingleSheet
open JointTopology.CellQuotients SimpleMaps.Transport
set_option backward.isDefEq.respectTransparency false
theorem diskKilled (A : Subcomplex X) (B : Subcomplex Y) (F : CellularMap X Y)
    (h : MapsTo F.map A.carrier B.carrier) {n : ℕ} (c : Index A n)
    (t : DiskOrientation.{0} n)
    (hc : ∀ z, F.map (characteristic X n c.val z) ∈ B.carrier) :
    layerPush A B F h n (diskClass A n c t) = 0 := by
  let H := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  let p := diskMap A n c ≫ onLayer A B F h n
  have hp (x) : p.map x ∈ (layer B n).subspace := Or.inl (hc x.down)
  have he : H.map (diskMap A n c) ≫ H.map (onLayer A B F h n) = 0 := by
    rw [← Functor.map_comp]
    exact killed ℤ ℤ p hp (n : ℤ)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) (t 1)

variable {Z : Type} [TopologicalSpace Z] {b : Z} {q : C(Y,Z)}
    [CWStructure (DeckSpec.Space q b)] {B : Subcomplex Y}
    {l : Choices q b B} {ω : ∀ n, DiskOrientation.{0} n}
    {T : Frame q b B ω l} {V : Chains (Pi1 Z b)}
    (d : Enumeration T V)
    (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))))
    (S : Subcomplex (DeckSpec.Space q b)) (h : T.B.carrier ⊆ S.carrier)
    (w : ∀ n, RelCell B n → Pi1 Z b)
    (sel : ∀ n c g, (T.idx n ⟨c,DeckChains.translate (l n c) g⟩).val ∈ S.cells n → g = w n c)

include hp h sel in
theorem localRow (n : ℕ) (x : group T.B ℤ ℤ n)
    (hx : layerPush T.B S (CellularMap.id _) h n x = 0) (k : Fin (V.r n)) :
    ∃ z : ℤ[Unit], coord d n x k = MonoidAlgebra.mapDomainRingHom ℤ
      (1 : Unit →* Pi1 Z b) z * Transport.unit (1,w n (d.index n k)) :=
  support T hp S h n (w n) (sel n) x hx (d.index n k)

include hp h sel in
theorem localBoundary (n : ℕ) (j : Fin (V.r ↑(n+1 : ℕ))) (k : Fin (V.r n))
    (hj : (T.idx (n+1) ⟨d.index (n+1) j,DeckChains.translate
      (l (n+1) (d.index (n+1) j)) (w (n+1) (d.index (n+1) j))⟩).val ∈ S.cells (n+1)) :
    ∃ z : ℤ[Unit], Transport.unit (1,w (n+1) (d.index (n+1) j)) *
      V.d n (Pi.single j 1) k = MonoidAlgebra.mapDomainRingHom ℤ
        (1 : Unit →* Pi1 Z b) z * Transport.unit (1,w n (d.index n k)) := by
  let c := d.index (n+1) j
  let a := T.idx (n+1) ⟨c,DeckChains.translate (l (n+1) c) (w (n+1) c)⟩
  let x := diskClass T.B (n+1) a (ω (n+1))
  let u := Transport.unit (1,w (n+1) c)
  have hx : coord d (n+1) x = u • Pi.single j 1 := by
    change GeometryRows.readRows _ (T.coord (n+1) (diskClass _ _ _ _)) = _
    unfold a
    rw [translated,← GeometryRows.readRows_single (b := b) (d.index (n+1)) j,
      ← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]
    rfl
  have kill : layerPush T.B S (CellularMap.id _) h (n+1) x = 0 :=
    diskKilled T.B S (CellularMap.id _) h a _ (P202.Topology.CellularApproximation.selected_disk_mem S a.val hj)
  have hk : layerPush T.B S (CellularMap.id _) h n (boundary T.B ℤ ℤ n x) = 0 := by
    have eq := DeckChains.Sweep.top_boundary (chainMapOf T.B S ℤ ℤ (CellularMap.id _) h) n x
    change boundary S ℤ ℤ n (layerPush T.B S (CellularMap.id _) h (n+1) x) =
      layerPush T.B S (CellularMap.id _) h n (boundary T.B ℤ ℤ n x) at eq
    rw [← eq,kill,map_zero]
  obtain ⟨z,hz⟩ := localRow d hp S h w sel n _ hk k
  rw [← coordBoundary,hx,map_smul] at hz
  exact ⟨z,hz⟩

include hp h sel in
theorem localMap {p : C(X,Z)} [CWStructure (DeckSpec.Space p b)]
    {A : Subcomplex X} {s : Choices p b A} {R : Frame p b A ω s}
    {U : Chains (Pi1 Z b)} (e : Enumeration R U) {a : SimpleMaps.Map U V}
    {F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b)}
    {hf : MapsTo F.map R.B.carrier T.B.carrier} (real : Realizes e d a F hf)
    (n : ℕ) (j : Fin (U.r n)) (k : Fin (V.r n))
    (hit : ∀ z, F.map ((s n (e.index n j)).val z) ∈ S.carrier) :
    ∃ z : ℤ[Unit], a.app n (Pi.single j 1) k = MonoidAlgebra.mapDomainRingHom ℤ
        (1 : Unit →* Pi1 Z b) z * Transport.unit (1,w n (d.index n k)) := by
  let c := R.idx n ⟨e.index n j,s n (e.index n j)⟩
  let x := diskClass R.B n c (ω n)
  have gen : coord e n x = Pi.single j 1 := by
    change GeometryRows.readRows _ (R.coord n _) = _
    rw [show R.coord n x = Finsupp.single (e.index n j) 1 from R.gen n _]
    exact GeometryRows.readRows_single _ _
  rw [← gen,real]
  apply localRow d hp S h w sel
  let h' : MapsTo F.map R.B.carrier S.carrier := fun _ hx => h (hf hx)
  have eq : layerPush R.B T.B F hf n ≫ layerPush T.B S (CellularMap.id _) h n =
      layerPush R.B S F h' n := by
    unfold layerPush
    rw [← Functor.map_comp]
    exact congrArg _ (PairMap.ext _ _ (by ext; rfl))
  change (layerPush R.B T.B F hf n ≫ layerPush T.B S (CellularMap.id _) h n) x = 0
  rw [eq]
  exact diskKilled _ _ _ _ c _ (by intro z; unfold c; rw [R.chart]; exact hit z)
end SingleSheet

namespace IntegralFiltration
open BasedComplex SimpleMaps.Transport
open private joinRows joinBasis from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
variable {G : Type} [Group G]

theorem ofProjection {T B : BasedComplex G}
    (hb : IntegralFiltration B)
    (j : ∀ i, Fin (B.r i) ↪ Fin (T.r i))
    (comm : ∀ i (x : T.V (i+1)) k, B.d i (fun a => x (j (i+1) a)) k = T.d i x (j i k))
    (w : ∀ i, Fin (T.r i) → Weight G)
    (entry : ∀ i a, a ∉ range (j (i+1)) → ∀ b, b ∉ range (j i) →
      ∃ z : ℤ[Unit], Transport.unit (w (i+1) a) * T.d i (Pi.single a 1) b =
        MonoidAlgebra.mapDomainRingHom ℤ (1 : Unit →* G) z * Transport.unit (w i b)) :
    IntegralFiltration T := by
  classical
  let R (i) := {x // x ∉ range (j i)}
  let r (i) := Fintype.card (R i)
  let σ (i) : (Fin (r i) ⊕ Fin (B.r i)) ≃ Fin (T.r i) :=
    ((Equiv.sumCongr (Fintype.equivFin (R i)).symm (Equiv.ofInjective _ (j i).injective)).trans
      (Equiv.sumComm _ _)).trans (Equiv.Set.sumCompl (range (j i)))
  have miss (i) (x) : σ i (.inl x) ∉ range (j i) := ((Fintype.equivFin (R i)).symm x).property
  let e := fun i => joinRows (G := G) (σ i)
  have proj (i) (x : T.V i) : ((e i).symm x).2 = fun k => x (j i k) := rfl
  refine peel T B hb r σ e (fun i => (joinBasis _).1) (fun i => (joinBasis _).2)
    ?_ (fun i k => w i (σ i (.inl k))) (fun i a b => entry i _ (miss _ a) _ (miss _ b))
  intro i x
  rw [proj,proj]
  exact funext (comm i x)
end IntegralFiltration

namespace ConeComparison
open SimpleMaps.Transport
open private shiftExists succAll joinBasis joinRows from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
variable {G : Type} [Group G] {U V U' V' : Chains G}

structure Projection (U U' : Chains G) where
  j : ∀ i, Fin (U'.r i) ↪ Fin (U.r i)
  comm : ∀ i (x : U.V (i+1)), U'.d i (fun k => x (j (i+1) k)) = fun k => U.d i x (j i k)

def IntegralAt (x : ℤ[G]) (u v : Weight G) :=
  ∃ z : ℤ[Unit], Transport.unit u * x = MonoidAlgebra.mapDomainRingHom ℤ
    (1 : Unit →* G) z * Transport.unit v

lemma integralZero (u v : Weight G) : IntegralAt 0 u v :=
  ⟨0,by simp⟩

private lemma evalJoin {a b c : ℕ} (σ : (Fin a ⊕ Fin b) ≃ Fin c)
    (e : ((Fin a → ℤ[G]) × (Fin b → ℤ[G])) ≃ₗ[ℤ[G]] (Fin c → ℤ[G]))
    (l : ∀ j, e (Pi.single j 1,0) = Pi.single (σ (.inl j)) 1)
    (r : ∀ j, e (0,Pi.single j 1) = Pi.single (σ (.inr j)) 1)
    (x y i) : e (x,y) (σ i) = Sum.elim x y i := by
  have eq : e.toLinearMap ∘ₗ (joinRows σ).symm.toLinearMap = LinearMap.id := by
    apply (Pi.basisFun ℤ[G] _).ext
    intro j
    rw [Pi.basisFun_apply]
    obtain ⟨k,rfl⟩ := σ.surjective j
    change e ((joinRows σ).symm (Pi.single (σ k) 1)) = Pi.single (σ k) 1
    cases k with
    | inl j => rw [← (joinBasis σ).1 j,LinearEquiv.symm_apply_apply,l,(joinBasis σ).1]
    | inr j => rw [← (joinBasis σ).2 j,LinearEquiv.symm_apply_apply,r,(joinBasis σ).2]
  have he := DFunLike.congr_fun eq (joinRows σ (x,y))
  change e ((joinRows σ).symm (joinRows σ (x,y))) = joinRows σ (x,y) at he
  rw [LinearEquiv.symm_apply_apply] at he
  rw [he]
  change Sum.elim x y (σ.symm (σ i)) = _
  rw [Equiv.symm_apply_apply]

set_option maxHeartbeats 2000000 in
lemma coneStep {a : SimpleMaps.Map U V} {a' : SimpleMaps.Map U' V'}
    {K L : BasedComplex G} (c : Cone a K) (d : Cone a' L) (hl : IntegralFiltration L)
    (p : Projection U U') (q : Projection V V')
    (square : ∀ i (x : U.V i), a'.app i (fun j => x (p.j i j)) = fun k => a.app i x (q.j i k))
    (w : ∀ i, Fin (V.r i) → Weight G)
    (hv : ∀ i j, j ∉ range (q.j (i+1)) → ∀ k, k ∉ range (q.j i) →
      IntegralAt (V.d i (Pi.single j 1) k) (w (i+1) j) (w i k))
    (hu : ∀ i j, j ∉ range (p.j (i+1)) → ∀ k, k ∉ range (p.j i) →
      U.d i (Pi.single j 1) k = 0)
    (ha : ∀ i j, j ∉ range (p.j i) → ∀ k, k ∉ range (q.j i) →
      IntegralAt (a.app i (Pi.single j 1) k) 1 (w i k)) :
    IntegralFiltration K := by
  choose σ sl sr using c.basis
  choose τ tl tr using d.basis
  let j (i : ℤ) := (q.j (i+1)).sumMap (p.j i)
  obtain ⟨r,hr⟩ := shiftExists (fun i => Fin (L.r i) ↪ Fin (K.r i))
    (fun i => ((τ i).symm.toEmbedding.trans (j i)).trans (σ i).toEmbedding)
  obtain ⟨u,hu'⟩ := shiftExists (fun i => Fin (K.r i) → Weight G)
    (fun i x => Sum.elim (w (i+1)) (fun _ => 1) ((σ i).symm x))
  have ev (i x y z) := evalJoin (σ i) (c.e i) (sl i) (sr i) x y z
  have proj (i x y) : (fun k => c.e i (x,y) (r (i+1) k)) =
      d.e i ((fun k => x (q.j (i+1) k)),(fun k => y (p.j i k))) := by
    funext k
    obtain ⟨z,rfl⟩ := (τ i).surjective k
    rw [hr,evalJoin _ _ (tl i) (tr i)]
    simp only [Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.symm_apply_apply,ev]
    cases z <;> rfl
  have missL (i x) (h : σ i (.inl x) ∉ range (r (i+1))) : x ∉ range (q.j (i+1)) := by
    rintro ⟨k,rfl⟩
    apply h
    refine ⟨τ i (.inl k),?_⟩
    rw [hr]
    simp only [Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.symm_apply_apply]
    rfl
  have missR (i x) (h : σ i (.inr x) ∉ range (r (i+1))) : x ∉ range (p.j i) := by
    rintro ⟨k,rfl⟩
    apply h
    refine ⟨τ i (.inr k),?_⟩
    rw [hr]
    simp only [Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.symm_apply_apply]
    rfl
  apply IntegralFiltration.ofProjection hl r _ u
  · apply succAll
    intro i x hx y hy
    change IntegralAt _ _ _
    obtain ⟨x,rfl⟩ := (σ (i+1)).surjective x
    obtain ⟨y,rfl⟩ := (σ i).surjective y
    simp only [hu',Equiv.symm_apply_apply]
    cases x with
    | inl x =>
      rw [← sl,c.boundary,map_zero,add_zero,map_zero,neg_zero,ev]
      cases y with
      | inl y => exact hv _ _ (missL _ _ hx) _ (missL _ _ hy)
      | inr y => exact integralZero _ _
    | inr x =>
      rw [← sr,c.boundary,map_zero,zero_add,ev]
      cases y with
      | inl y => exact ha _ _ (missR _ _ hx) _ (missL _ _ hy)
      | inr y =>
        simp only [Sum.elim_inr,Pi.neg_apply,hu _ _ (missR _ _ hx) _ (missR _ _ hy),neg_zero]
        exact integralZero _ _
  · apply succAll
    intro i x k
    obtain ⟨⟨y,z⟩,rfl⟩ := (c.e (i+1)).surjective x
    rw [proj,d.boundary,c.boundary,q.comm,p.comm,square]
    exact congrFun (proj i (V.d (i+1) y + a.app (i+1) z) (-U.d i z)).symm k

end ConeComparison
namespace ConeComparison
open SimpleMaps.Transport
set_option backward.isDefEq.respectTransparency false
variable {Z : Type} [TopologicalSpace Z] {b : Z}
  {p : C(X,Z)} {A C : Subcomplex X} {l : Choices p b A}
  {ω : ∀ n, DiskOrientation.{0} n}

def restrictCells (h : A.carrier ⊆ C.carrier) (n : ℕ) : RelCell C n ↪ RelCell A n :=
  ⟨fun c => ⟨c.val,fun hc => c.property (DeckChains.nested_cells A C h n hc)⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun a : RelCell A n => a.val) eq)⟩

def restricted (h : A.carrier ⊆ C.carrier) (l : Choices p b A) : Choices p b C :=
  fun n c => l n (restrictCells h n c)

section
variable {U U' : Chains (Pi1 Z b)}
  [CWStructure (DeckSpec.Space p b)]
  {R : Frame p b A ω l}

theorem projectedCells (R : Frame p b A ω l) (n) (c : Cell (DeckSpec.Space p b) n) :
    ∃ i : Cell X n, MapsTo (DeckSpec.projection p b) (openCell _ n c) (openCell X n i) := by
  obtain ⟨k,rfl⟩ := (R.allCells n).surjective c
  obtain ⟨i,hi⟩ := k.property
  refine ⟨i,?_⟩
  rintro _ ⟨z,rfl⟩
  refine ⟨z,?_⟩
  unfold interiorMap
  rw [Function.comp_apply,R.charts]
  exact (hi _).symm

theorem onLargerPair (R : Frame p b A ω l) (h : A.carrier ⊆ C.carrier)
    (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b)))) :
    Nonempty (Frame p b C ω (restricted h l)) := by
  have cont : Continuous (DeckSpec.projection p b) := continuous_fst.comp continuous_subtype_val
  obtain ⟨S,hs⟩ := carrierOfCells _ ((subcomplexClosed C).preimage cont) (by
    rintro n j ⟨x,hx,hc⟩ y hy
    obtain ⟨i,hi⟩ := projectedCells R n j
    obtain ⟨z,hz⟩ := hi hx
    obtain ⟨v,hv⟩ := hi hy
    change DeckSpec.projection p b y ∈ C.carrier
    rw [← hv,← DeckChains.cell_mem C i v,DeckChains.cell_mem C i z,hz]
    exact hc)
  obtain ⟨a,ha⟩ := DeckChains.action_exists hs R.allCells R.charts
  choose idx hi using DeckChains.index_lifts hs R.allCells R.charts
  choose basis gen perm using fun n => DeckChains.basisWithOrientation a n (ω n)
  choose coord one eq using fun n => DeckChains.degree_coordinates a ha (idx n) (hi n)
    (basis n) (perm n) hp (restricted h l n)
  obtain ⟨δ,bd,_⟩ := DeckChains.coordinateBoundary C a coord eq
  refine ⟨⟨S,hs,R.allCells,R.charts,a,ha,(existsComparison a).1.some,idx,hi,coord,?_,eq,δ,bd⟩⟩
  intro n j
  rw [← gen]
  exact one n j

set_option maxHeartbeats 1600000 in
theorem quotient (h : A.carrier ⊆ C.carrier) {R' : Frame p b C ω (restricted h l)}
    (e : Enumeration R U) (d : Enumeration R' U') :
    ∃ (P : Projection U U') (hh : R.B.carrier ⊆ R'.B.carrier),
      (∀ n y k, coord d n (layerPush R.B R'.B (CellularMap.id _) hh n y) k =
        coord e n y (P.j n k)) ∧
      ∀ (n : ℕ) j, j ∉ range (P.j n) → (e.index n j).val ∈ C.cells n := by
  classical
  have hh : R.B.carrier ⊆ R'.B.carrier := by
    rw [R.carrier,R'.carrier]
    exact preimage_mono h
  let j : ∀ i, Fin (U'.r i) ↪ Fin (U.r i)
    | .ofNat n => ((d.index n).toEmbedding.trans (restrictCells h n)).trans (e.index n).symm.toEmbedding
    | .negSucc n => @Function.Embedding.ofIsEmpty _ _
      (by have := d.negative (Int.negSucc n) (by omega); rw [this]; infer_instance)
  have kept (n : ℕ) (k) : e.index n (j n k) = restrictCells h n (d.index n k) :=
    (e.index n).apply_symm_apply _
  have miss (n : ℕ) (i) (hi : i ∉ range (j n)) : (e.index n i).val ∈ C.cells n := by
    by_contra bad
    obtain ⟨k,hk⟩ := (d.index n).surjective ⟨_,bad⟩
    apply hi
    refine ⟨k,(e.index n).injective ?_⟩
    rw [kept,hk]
    rfl
  obtain ⟨a,ha⟩ := realize e d (CellularMap.id _) hh (fun _ _ => rfl)
  have gen (n : ℕ) (i) : coord e n (diskClass R.B n
      (R.idx n ⟨e.index n i,l n (e.index n i)⟩) (ω n)) = Pi.single i 1 := by
    change GeometryRows.readRows _ (R.coord n _) = _
    unfold diskClass
    rw [R.gen]
    exact GeometryRows.readRows_single _ _
  have app (n : ℕ) (x : U.V n) (k) : a.app n x k = x (j n k) := by
    suffices (LinearMap.proj k).comp (a.app n) =
        (LinearMap.proj (j n k) : U.V n →ₗ[ℤ[Pi1 Z b]] ℤ[Pi1 Z b]) from DFunLike.congr_fun this x
    apply (Pi.basisFun ℤ[Pi1 Z b] _).ext
    intro i
    rw [Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.proj_apply]
    by_cases hi : i ∈ range (j n)
    · obtain ⟨t,rfl⟩ := hi
      rw [← gen n (j n t),ha,gen,kept]
      let c := R'.idx n ⟨d.index n t,restricted h l n (d.index n t)⟩
      rw [DeckChains.push_disk _ _ (CellularMap.id _) hh _ c (fun z => by
        unfold c; rw [R.chart,R'.chart]; rfl) (ω n)]
      have eq : coord d n (diskClass R'.B n c (ω n)) = Pi.single t 1 := by
        change GeometryRows.readRows _ (R'.coord n _) = _
        unfold c diskClass
        rw [R'.gen]
        exact GeometryRows.readRows_single _ _
      rw [eq]
      simp [Pi.single_apply]
    · have zero : a.app n (Pi.single i 1) = 0 := by
        rw [← gen,ha]
        rw [SingleSheet.diskKilled _ _ (CellularMap.id _) hh _ _ (by
          intro z
          rw [R'.carrier,mem_preimage,R.chart]
          change DeckSpec.projection p b ((l n (e.index n i)).val z) ∈ C.carrier
          rw [(l n (e.index n i)).property]
          exact
            P202.Topology.CellularApproximation.selected_disk_mem C _ (miss n i hi) z),map_zero]
      rw [zero,Pi.single_eq_of_ne (fun eq => hi ⟨k,eq⟩)]
      rfl
  have comm (i) (x : U.V (i+1)) :
      U'.d i (fun k => x (j (i+1) k)) = fun k => U.d i x (j i k) := by
    cases i with
    | ofNat n =>
      have he : a.app (↑(n+1 : ℕ)) x = _ := funext (app (n+1) x)
      erw [← he,a.comm]
      exact funext (app _ _)
    | negSucc n =>
      funext k
      have := d.negative (Int.negSucc n) (by omega)
      have hk := k.isLt
      omega
  exact ⟨⟨j,comm⟩,hh,fun n y k => by rw [← ha]; exact app n _ k,miss⟩
end

lemma removed {n : ℕ} (c : RelCell A n) (hC : C.carrier = A.carrier ∪ openCell X n c.val)
    {m : ℕ} (a : RelCell A m) (ha : a.val ∈ C.cells m) :
    (⟨m,a⟩ : Σ r, RelCell A r) = ⟨n,c⟩ := by
  let z : OpenDisk m := ⟨0,by simp⟩
  have hx := (DeckChains.cell_mem C a.val z).mp ha
  rw [hC] at hx
  have hx' := hx.resolve_left (mt (DeckChains.cell_mem A a.val z).mpr a.property)
  have e : (⟨m,a.val⟩ : Σ r, Cell X r) = ⟨n,c.val⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _ ⟨z,rfl⟩ hx'
  obtain ⟨a,ha⟩ := a
  obtain ⟨c,hc⟩ := c
  cases e
  rfl

variable {B D : Subcomplex Y} {q : C(Y,Z)} {n : ℕ}

lemma hitOld (hab : A.carrier = f ⁻¹' B.carrier) (c : RelCell A n)
    (hC : C.carrier = A.carrier ∪ openCell X n c.val)
    (hD : C.carrier = f ⁻¹' D.carrier)
    {m : ℕ} (a : RelCell B m) (ha : a.val ∈ D.cells m) (z : OpenDisk m) :
    f.symm (interiorMap Y m a.val z) ∈ openCell X n c.val := by
  have hd := (DeckChains.cell_mem D a.val z).mp ha
  have hb := mt (DeckChains.cell_mem B a.val z).mpr a.property
  have h : f.symm (interiorMap Y m a.val z) ∈ C.carrier := by
    rwa [hD,mem_preimage,f.apply_symm_apply]
  rw [hC,hab] at h
  exact h.resolve_left (by rwa [mem_preimage,f.apply_symm_apply])

def Goal (f : X ≃ₜ Y) (q : C(Y,Z)) (b : Z) (A : Subcomplex X) (B : Subcomplex Y) :=
  ∀ {U V : Chains (Pi1 Z b)} (a : SimpleMaps.Map U V),
    Lifted A B ⟨f,f.continuous⟩ q b a →
    ∃ K : BasedComplex (Pi1 Z b), Nonempty (Cone a K) ∧ IntegralFiltration K

section
variable [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
    {s : Choices q b B}
    {R : Frame p b A ω l} {T : Frame q b B ω s}
    {U V U' V' : Chains (Pi1 Z b)} (e : Enumeration R U) (d : Enumeration T V)
    {F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b)}
    {hf : MapsTo F.map R.B.carrier T.B.carrier}
    {a : SimpleMaps.Map U V}

set_option maxHeartbeats 2000000 in
lemma localStep (h : Refines P Q f)
    (hab : A.carrier = f ⁻¹' B.carrier) (c : RelCell A n) (sk : skeletonLT X n ⊆ A.carrier)
    (hC : C.carrier = A.carrier ∪ openCell X n c.val)
    (hD : C.carrier = f ⁻¹' D.carrier)
    (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))))
    (val : ∀ x, (F.map x).val = (f x.val.1,x.val.2))
    (real : Realizes e d a F hf)
    (u : Projection U U') (v : Projection V V')
    (hu : ∀ (m : ℕ) j, j ∉ range (u.j m) → (e.index m j).val ∈ C.cells m)
    (hv : ∀ (m : ℕ) j, j ∉ range (v.j m) → (d.index m j).val ∈ D.cells m)
    {a' : SimpleMaps.Map U' V'}
    (sq : ∀ i (x : U.V i), a'.app i (fun j => x (u.j i j)) = fun k => a.app i x (v.j i k))
    {K L : BasedComplex (Pi1 Z b)} (kc : Cone a K) (lc : Cone a' L)
    (hl : IntegralFiltration L) : IntegralFiltration K := by
  let t := F.map.comp (l n c).val
  have ht (z) : DeckSpec.projection q b (t z) = f (characteristic X n c.val z) := by
    change (F.map _).val.1 = _
    rw [val]
    exact congrArg f ((l n c).property z)
  obtain ⟨S,hS⟩ := SingleSheet.subcomplex h hab T.carrier sk t ht
    (covering_to_library (Covering.pullCovering q hp)) (projectedCells T)
  have sub : T.B.carrier ⊆ S.carrier := by rw [hS]; exact subset_union_left
  have inj : InjOn (DeckSpec.projection q b) (S.carrier \ T.B.carrier) := by
    rw [hS]
    intro x hx y hy eq
    exact SingleSheet.injective hab T.carrier sk t ht
      ⟨hx.1.resolve_left hx.2,hx.2⟩ ⟨hy.1.resolve_left hy.2,hy.2⟩ eq
  choose w sel using SingleSheet.chooseWeights T S inj
  let weight : ∀ i, Fin (V.r i) → Weight (Pi1 Z b)
    | .ofNat m => fun j => (1,w m (d.index m j))
    | .negSucc _ => fun _ => 1
  apply coneStep kc lc hl u v sq weight
  · rintro (m|m) j hj k hk
    · have hit : interiorMap Y (m+1) (d.index (m+1) j).val ⟨0,by simp⟩ ∈
          DeckSpec.projection q b '' S.carrier := by
        obtain ⟨z,hz⟩ := hitOld hab c hC hD _ (hv (m+1) j hj) ⟨0,by simp⟩
        refine ⟨t (interiorInclusion n z),by rw [hS]; exact Or.inr ⟨_,rfl⟩,?_⟩
        rw [ht]
        exact (congrArg f hz).trans (f.apply_symm_apply _)
      exact SingleSheet.localBoundary d hp S sub w sel m j k
        (SingleSheet.selectedOfImage T S _ _ (sel _) _ _ hit)
    · have := d.negative (Int.negSucc m) (by omega)
      have h' := k.isLt
      omega
  · rintro (m|m) j hj k hk
    · have x := congrArg Sigma.fst (removed c hC _ (hu (m+1) j hj))
      have y := congrArg Sigma.fst (removed c hC _ (hu m k hk))
      change m+1 = n at x
      change m = n at y
      omega
    · have := e.negative (Int.negSucc m) (by omega)
      have h' := k.isLt
      omega
  · rintro (m|m) j hj k hk
    · have hx : ∀ z, F.map ((l m (e.index m j)).val z) ∈ S.carrier := by
        have he := removed c hC _ (hu m j hj)
        have hm : m = n := congrArg Sigma.fst he
        subst m
        have eq : e.index n j = c := eq_of_heq (Sigma.mk.inj he).2
        intro z
        rw [eq,hS]
        exact Or.inr ⟨z,rfl⟩
      have hu1 : Transport.unit (1 : Weight (Pi1 Z b)) = 1 := rfl
      unfold IntegralAt
      rw [hu1,one_mul]
      exact SingleSheet.localMap d hp S sub w sel e real m j k hx
    · have := d.negative (Int.negSucc m) (by omega)
      have h' := k.isLt
      omega
end

set_option maxHeartbeats 3600000 in
lemma inductionStep (h : Refines P Q f) (hab : A.carrier = f ⁻¹' B.carrier)
    (c : RelCell A n) (sk : skeletonLT X n ⊆ A.carrier)
    (hC : C.carrier = A.carrier ∪ openCell X n c.val)
    (hD : C.carrier = f ⁻¹' D.carrier)
    (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))))
    (ih : Goal f q b C D) : Goal f q b A B := by
  intro U V a ha
  obtain ⟨K,⟨kc⟩⟩ := liftedCone f hab q a ha
  refine ⟨K,⟨kc⟩,?_⟩
  obtain ⟨o,l,s,cR,cT,R,T,e,d,F,hf,val,real⟩ := ha
  have h₁ : A.carrier ⊆ C.carrier := by rw [hC]; exact subset_union_left
  have h₂ : B.carrier ⊆ D.carrier := by
    intro y hy
    obtain ⟨x,rfl⟩ := f.surjective y
    have hx := h₁ (show x ∈ A.carrier by rw [hab]; exact hy)
    rw [hD] at hx
    exact hx
  obtain ⟨R'⟩ := onLargerPair R h₁ hp
  obtain ⟨T'⟩ := onLargerPair T h₂ hp
  letI := P.finiteCells
  letI := Q.finiteCells
  obtain ⟨U',⟨e'⟩⟩ := GeometryRows.enumerate R'
  obtain ⟨V',⟨d'⟩⟩ := GeometryRows.enumerate T'
  obtain ⟨u,hu,pu,ku⟩ := quotient h₁ e e'
  obtain ⟨v,hv,pv,kv⟩ := quotient h₂ d d'
  have hf' : MapsTo F.map R'.B.carrier T'.B.carrier := by
    rw [R'.carrier,T'.carrier,hD]
    intro x hx
    change (F.map x).val.1 ∈ D.carrier
    rw [val]
    exact hx
  have he : ∀ g x, F.map (DeckSpec.move g x) = DeckSpec.move g (F.map x) := by
    intro g x
    apply Subtype.ext
    rw [val]
    change (_,_) = ((F.map x).val.1,HCover.Spec.prepend g (F.map x).val.2)
    rw [val]
    rfl
  obtain ⟨a',real'⟩ := realize e' d' F hf' he
  obtain ⟨L,⟨lc⟩,hl⟩ := ih a' ⟨o,_,_,cR,cT,R',T',e',d',F,hf',val,real'⟩
  refine localStep e d h hab c sk hC hD hp val real u v ku kv ?_ kc lc hl
  rintro (m|m) x
  · obtain ⟨y,rfl⟩ := (coord e m).surjective x
    have eq : layerPush R.B R'.B (CellularMap.id _) hu m ≫ layerPush R'.B T'.B F hf' m =
        layerPush R.B T.B F hf m ≫ layerPush T.B T'.B (CellularMap.id _) hv m := by
      unfold layerPush
      rw [← Functor.map_comp,← Functor.map_comp]
      exact congrArg _ (PairMap.ext _ _ (by ext; rfl))
    have step := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) y
    change layerPush R'.B T'.B F hf' m (layerPush R.B R'.B (CellularMap.id _) hu m y) =
      layerPush T.B T'.B (CellularMap.id _) hv m (layerPush R.B T.B F hf m y) at step
    have ep := funext (pu m y)
    erw [← ep,real',real,step]
    exact funext (pv m _)
  · funext k
    have := d'.negative (Int.negSucc m) (by omega)
    have hk := k.isLt
    omega
end ConeComparison

theorem subdivisionCones : subdivisionConesSpec := by
  intro X Y _ _ _ _ P Q f h A B hab Z _ q b hp
  intro U V a ha
  refine Refines.relativeInduction h (ConeComparison.Goal f q b) ?_ ?_ A B hab a ha
  · intro C D hc hd U V a ha
    exact ConeComparison.fullPair (f := f) (by rw [hc,hd,preimage_univ]) hc hd q a ha
  · intro A B hab n c sk C hc D hd ih U V a ha
    exact ConeComparison.inductionStep h hab c sk hc hd hp ih a ha

end IndexGeometry.TOP08.Subdivision
