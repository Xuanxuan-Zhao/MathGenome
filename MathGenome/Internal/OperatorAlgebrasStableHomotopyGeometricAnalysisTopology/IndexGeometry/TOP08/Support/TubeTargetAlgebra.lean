import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeTargetAlgebra
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SmoothPD
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DeckChains

noncomputable section
namespace IndexGeometry.TOP08.TubeTarget.Cap
open P202.Cellular P202Specs.Topology JointTopology.Homotopy DeckSpec SmoothPDSpec
open KTheoryFoundations.EquivariantPrismChainsSpec DualCells SimpleMaps
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
  {b : X} {c : Y} {A B : Subcomplex X} {T U : Subcomplex Y}
  {C D : Chains (Pi1 X b)} {M N : Chains (Pi1 Y c)}
  {n p q : ℕ}

theorem entry_push {j : C(IdSpace b,IdSpace c)} {ρ : RingOf (Pi1 X b) →+* RingOf (Pi1 Y c)}
    (hρ : ∀ x, bar (ρ x) = ρ (bar x))
    {P : Model A b C} {P' : Model T c M} {u : ∀ k : ℕ, Fin (M.r k) → Option (Fin (C.r k))}
    {Q : Model B b D} {Q' : Model U c N} {v : ∀ k : ℕ, Fin (N.r k) → Option (Fin (D.r k))}
    (hp : extendsRead j ρ P P' u) (hq : extendsRead j ρ Q Q' v)
    (w : ZChain (IdSpace b) n) (e : p+q=n) (a : Fin (M.r p)) (d : Fin (N.r q)) :
    entry P' Q' (push j n w) p q e a d =
      ρ (pad (fun l => pad (entry P Q w p q e l) (v q d)) (u p a)) := by
  change entry P' Q' (Finsupp.mapDomain (fun s : S (IdSpace b) n => post j s) w) p q e a d = _
  unfold entry
  rw [Finsupp.sum_mapDomain_index]
  case h_zero => intros; exact zero_smul _ _
  case h_add => intros; exact add_smul _ _ _
  have hf (s : S (IdSpace b) n) : front e (post j s) = post j (front e s) := rfl
  have hb (s : S (IdSpace b) n) : back e (post j s) = post j (back e s) := rfl
  unfold extendsRead at hp hq
  simp only [hf,hb,hp,hq,hρ,← map_mul]
  cases u p a <;> cases v q d <;>
    simp [pad,Finsupp.sum]

end IndexGeometry.TOP08.TubeTarget.Cap
namespace IndexGeometry.TOP08.TubeTarget.Scalars
open SimpleMaps DeckSpec SmoothPDSpec
open scoped MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {G H : Type} [Group G] [Group H] (φ : G ≃* H)
  {n m : ℕ} {C D U : Chains G}

lemma involution (x : RingOf G) : bar (coeff φ x) = coeff φ (bar x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y h k => simp only [map_add,h,k]
  | single g a => simp [coeff,bar]

lemma apply_basis (a : (Fin n → RingOf G) →ₗ[RingOf G] (Fin m → RingOf G))
    (j : Fin n) (k : Fin m) :
    matrix φ a (Pi.single j 1) k = coeff φ (a (Pi.single j 1) k) := by
  rw [← row_single φ j, apply_row]
  rfl

def dual (E : Dual n C U) : Dual n (chains φ C) (chains φ U) where
  index := E.index
  diff p i e j k := by
    dsimp only [chains]
    rw [apply_basis,apply_basis,E.diff,involution,map_zsmul]

def changeMap (f : Map C D) : Map (chains φ C) (chains φ D) where
  app i := matrix φ (f.app i)
  comm i x := by
    obtain ⟨y,rfl⟩ := (row φ (C.r (i+1))).surjective x
    dsimp only [chains]
    rw [apply_row,apply_row,apply_row,apply_row,f.comm]

def acyclic (K : BasedComplex G) : BasedComplex H where
  r := K.r
  bounded := K.bounded
  d i := matrix φ (K.d i)
  size := K.size
  order := K.order
  exactAt i := by
    apply SetLike.ext
    intro x
    obtain ⟨y,rfl⟩ := (row φ (K.r (i+1))).surjective x
    rw [LinearMap.mem_ker,apply_row,map_eq_zero_iff _ (row φ _).injective,
      ← LinearMap.mem_ker,K.exactAt,LinearMap.mem_range,LinearMap.mem_range]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨_,apply_row φ _ z⟩
    · rintro ⟨w,h⟩
      obtain ⟨z,rfl⟩ := (row φ (K.r (i+1+1))).surjective w
      rw [apply_row] at h
      exact ⟨z,(row φ _).injective h⟩

variable {K : BasedComplex G} {f : Map C D}

def coneRows (a : Cone f K) (i : ℤ) :
    ((Fin (D.r (i+1)) → RingOf H) × (Fin (C.r i) → RingOf H)) ≃ₗ[RingOf H]
      (Fin (K.r (i+1)) → RingOf H) :=
  let e := (row φ (D.r (i+1))).prodCongr (row φ (C.r i))
  let t := (e.symm.trans (a.e i).toAddEquiv).trans (row φ (K.r (i+1)))
  { t with
    map_smul' := by
      intro r x
      obtain ⟨s,rfl⟩ := (coeff φ).surjective r
      obtain ⟨⟨y,z⟩,rfl⟩ := e.surjective x
      have he : coeff φ s • e (y,z) = e (s • (y,z)) :=
        Prod.ext (row_mul φ s y).symm (row_mul φ s z).symm
      rw [he]
      change row φ _ (a.e i (e.symm (e (s • (y,z))))) =
        coeff φ s • row φ _ (a.e i (e.symm (e (y,z))))
      rw [e.symm_apply_apply,e.symm_apply_apply,map_smul,row_mul] }

lemma cone_apply (a : Cone f K) (i : ℤ) (y : D.V (i+1)) (x : C.V i) :
    coneRows φ a i (row φ _ y,row φ _ x) = row φ _ (a.e i (y,x)) := by
  change row φ _ (a.e i ((row φ _).symm (row φ _ y),(row φ _).symm (row φ _ x))) = _
  rw [AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]

def cone (a : Cone f K) : Cone (changeMap φ f) (acyclic φ K) where
  e := coneRows φ a
  basis i := by
    obtain ⟨σ,h,k⟩ := a.basis i
    refine ⟨σ,?_,?_⟩
    · intro j
      simpa only [row_single,map_zero,h] using!
        cone_apply φ a i (Pi.single j 1) 0
    · intro j
      simpa only [row_single,map_zero,k] using!
        cone_apply φ a i 0 (Pi.single j 1)
  boundary i y x := by
    obtain ⟨v,rfl⟩ := (row φ (D.r (i+1+1))).surjective y
    obtain ⟨u,rfl⟩ := (row φ (C.r (i+1))).surjective x
    dsimp only [acyclic,changeMap,chains]
    rw [cone_apply,apply_row,a.boundary,apply_row,apply_row,apply_row,
      ← map_add,← map_neg (row φ (C.r i)),cone_apply]

def compare (K : BasedComplex G) : Transport.Change φ.toMonoidHom K (acyclic φ K) where
  idx _ := Equiv.refl _
  w _ _ := (1,1)
  bd i j k := by
    have h : Transport.unit ((1,1) : Transport.Weight H) = 1 := rfl
    rw [h,one_mul,mul_one]
    exact apply_basis φ (K.d i) j k

theorem simple (hf : torsion f 0) : torsion (changeMap φ f) 0 := by
  obtain ⟨T,a,L,P,h⟩ := hf
  obtain ⟨M⟩ := BasedComplex.hasSplit (acyclic φ T)
  obtain ⟨Q⟩ := BasedComplex.hasPresentation M
  refine ⟨_,cone φ a,M,Q,?_⟩
  rw [← (compare φ T).value_eq L P M Q,h,map_zero]

end IndexGeometry.TOP08.TubeTarget.Scalars

namespace IndexGeometry.TOP08.TubeTarget.Cap
open SimpleMaps DeckSpec SmoothPDSpec SmoothPD.Adjoint
open scoped Classical
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [Group G] {C D M N U : Chains G} {n : ℕ}

lemma compose_zero {L R S : Chains G} {f : Map L R} {g : Map R S}
    (hf : torsion f 0) (hg : torsion g 0) : torsion (comp g f) 0 := by
  simpa only [add_zero] using chainCompositionProof f g 0 0 hf hg

lemma cancel_sign (i j : ℤ) (x : RingOf G) :
    sign (i*j) • bar (sign (j*i) • bar x) = x := by
  rw [map_zsmul,SmoothPD.bar_bar,smul_smul,mul_comm j i,sign_sq,one_smul]

/-- Enlarge the output, take the signed adjoint, enlarge its output,
and take the adjoint again. Each step preserves simplicity. -/
theorem extend_simple (E : Dual n C U) (f : Map U D) (hf : torsion f 0)
    {u : ∀ k : ℕ, Fin (M.r k) → Option (Fin (C.r k))}
    {v : ∀ k : ℕ, Fin (N.r k) → Option (Fin (D.r k))}
    (hu : embeds C M u) (hv : embeds D N v) :
    ∃ (V : Chains G) (F : Dual n M V) (g : Map V N), torsion g 0 ∧
      ∀ (p q : ℕ) (e : p+q=n) j k,
        g.app q (Pi.single (F.index p q (by omega) j) 1) k =
        pad (fun a => pad (f.app q (Pi.single (E.index p q (by omega) a) 1)) (v q k)) (u p j) := by
  obtain ⟨a,ha,ra⟩ := hu
  obtain ⟨b,hb,rb⟩ := hv
  obtain ⟨W,⟨H⟩⟩ := dualExists n N
  obtain ⟨V,⟨F⟩⟩ := dualExists n M
  obtain ⟨t,ht⟩ := adjoint_exists E H (comp b f)
  obtain ⟨g,hg⟩ := adjoint_exists H F (comp a t)
  have st := adjoint_simple E H ht (compose_zero hf hb)
  refine ⟨V,F,g,adjoint_simple H F hg (compose_zero st ha),?_⟩
  intro p q e j k
  rw [hg q p (by omega)]
  simp only [comp,LinearMap.comp_apply,ra]
  cases u p j with
  | none => simp [pad]
  | some l =>
    rw [pad,pad,ht p q (by omega),cancel_sign]
    exact rb q _ k

open P202.Cellular P202Specs.Topology JointTopology.Homotopy
open KTheoryFoundations.EquivariantPrismChainsSpec DualCells
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
  {b : X} {c : Y} {A B : Subcomplex X} {T R : Subcomplex Y}
  {L K Z : Chains (Pi1 X b)} {P : Model A b L} {Q : Model B b K}

theorem transport_matrix {n : ℕ} {j : C(IdSpace b,IdSpace c)} {φ : Pi1 X b ≃* Pi1 Y c}
    (l : Enlargement j φ P T) (r : Enlargement j φ Q R)
    {w : ZChain (IdSpace b) n} {E : Dual n L Z} {f : Map Z K}
    (h : capMatrix false P Q w E f) (hf : torsion f 0) :
    ∃ (V : Chains (Pi1 Y c)) (F : Dual n l.target V) (g : Map V r.target),
      capMatrix false l.model r.model (push j n w) F g ∧ torsion g 0 := by
  obtain ⟨V,F,g,hg,eq⟩ := extend_simple (Scalars.dual φ E) (Scalars.changeMap φ f)
    (Scalars.simple φ hf) l.simple r.simple
  refine ⟨V,F,g,?_,hg⟩
  intro p q e i k
  rw [eq p q e]
  simp only [Bool.false_eq_true,ite_false]
  rw [entry_push (ρ := (Scalars.coeff φ).toRingHom) (Scalars.involution φ) l.read r.read]
  cases l.old p i with
  | none => simp [pad]
  | some x =>
    cases r.old q k with
    | none => simp [pad]
    | some y =>
      simp only [pad,Scalars.changeMap,Scalars.dual,Scalars.apply_basis]
      exact congrArg (Scalars.coeff φ) (h p q e x y)

end IndexGeometry.TOP08.TubeTarget.Cap
