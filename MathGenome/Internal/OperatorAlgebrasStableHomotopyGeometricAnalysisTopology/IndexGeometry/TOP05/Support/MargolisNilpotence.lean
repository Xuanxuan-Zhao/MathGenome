import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MargolisCarryTensor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MargolisCarryModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MargolisNilpotence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MargolisQuotient

noncomputable section
namespace IndexGeometry.TOP05.MargolisNilpotence
open MargolisLineSpec MargolisLine MargolisLine.Periodic
open LinearMap (ker range)
variable {p : ℕ} {A : Steenrod p} {M : Representation A} {R : Minimal M}
  {s n : ℕ} {t e f : ℤ} {U H I : Layer R}

abbrev Dual (R : Minimal M) (s : ℕ) := Chain R s →ₗ[ZMod p] ZMod p

def Cocycle (H : Layer R) (s : ℕ) (t : ℤ) (a : Dual R s) : Prop :=
  H s t ≤ ker a ∧ ∀ v, a ((R.d s).f v) = 0

def Exact (H : Layer R) (t : ℤ) : ∀ s, Dual R s → Prop
  | 0, a => a = 0
  | i+1, a => ∃ b : Dual R i, H i t ≤ ker b ∧ a = b.comp (R.d i).f

theorem exact_eval {a : Dual R s} (ha : Exact H t s a) {v : Chain R s}
    (hv : closed H t s v) : a v = 0 := by
  cases s with
  | zero =>
    change a = 0 at ha
    rw [ha]; rfl
  | succ i =>
    obtain ⟨b,hb,rfl⟩ := ha
    exact hb hv

theorem detect [Fact p.Prime] {v : Chain R s} (hv : bad H s t v) :
    ∃ a, Cocycle H s t a ∧ a v = 1 := by
  let T := range (R.d s).f ⊔ H s t
  have hn : v ∉ T := by
    intro h
    obtain ⟨_,⟨w,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp h
    exact hv.2 w (by rw [add_sub_cancel_left]; exact hy)
  obtain ⟨a,ha,he⟩ := LinearMap.exists_extend_of_notMem
    (0 : T →ₗ[ZMod p] ZMod p) hn 1
  have kill : T ≤ ker a := fun u hu => LinearMap.congr_fun ha ⟨u,hu⟩
  exact ⟨a,⟨le_sup_right.trans kill,fun w => kill
    ((show range (R.d s).f ≤ T from le_sup_left) ⟨w,rfl⟩)⟩,he⟩

/-- A cochain representative for the connecting homomorphism, obtained
by extending along the injection and applying the coboundary. -/
def Connect (S : Step U H I e) (s : ℕ) (t : ℤ) (a : Dual R s) (b : Dual R (s+1)) :=
  ∃ g : Dual R s, U s (t+e) ≤ ker g ∧ a = g.comp (S.x s) ∧ b = g.comp (R.d s).f

theorem extend_along [Fact p.Prime] (S : Step U H I e) {a : Dual R s}
    (ha : I s t ≤ ker a) : ∃ b, Connect S s t a b := by
  let q := (U s (t+e)).mkQ
  have hk : ker (q.comp (S.x s)) ≤ ker a := by
    intro v hv
    apply ha
    rw [← S.pre]
    exact (Submodule.Quotient.mk_eq_zero _).mp hv
  obtain ⟨k,hk⟩ := Tor.factor_linear _ _ hk
  refine ⟨_,k.comp q,?_,hk,rfl⟩
  intro v hv
  change k (q v) = 0
  rw [show q v = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hv,map_zero]

theorem connect_exists [Fact p.Prime] (S : Step U H I e) {a : Dual R s}
    (ha : Cocycle I s t a) : ∃ b, Connect S s t a b := extend_along S ha.1

theorem Connect.cocycle {S : Step U H I e} {a : Dual R s} {b : Dual R (s+1)}
    (h : Connect S s t a b) (ha : Cocycle I s t a) : Cocycle H (s+1) (t+e) b := by
  obtain ⟨g,hg,rfl,rfl⟩ := h
  constructor
  · rw [S.image]
    apply sup_le
    · exact fun v hv => hg (S.stable s _ v hv)
    · rintro _ ⟨v,rfl⟩
      rw [LinearMap.mem_ker,LinearMap.comp_apply,S.commute]
      exact ha.2 v
  · intro v
    rw [LinearMap.comp_apply,dd,map_zero]

theorem Connect.eval {S : Step U H I e} {a : Dual R s} {b : Dual R (s+1)}
    (h : Connect S s t a b) {v : Chain R s} {w : Chain R (s+1)}
    (hw : (R.d s).f w - S.x s v ∈ U s (t+e)) : b w = a v := by
  obtain ⟨g,hg,rfl,rfl⟩ := h
  have he := hg hw
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at he
  exact he

/-- Iterating the two connecting maps on cochains. -/
def Iterate (E : Extension U H e f) :
    ℕ → ∀ s : ℕ, ℤ → Dual R s → Prop
  | 0, s, t, a => Exact H t s a
  | n+1, s, t, a => ∃ b c, Connect E.second s t a b ∧
      Connect E.first (s+1) (t+f) b c ∧ Iterate E n (s+2) (t+f+e) c

def LocallyNilpotent (E : Extension U H e f) : Prop :=
  ∀ s t a, Cocycle H s t a → ∃ n, Iterate E n s t a

theorem iterate_eval (E : Extension U H e f) {v : Chain R s} {a : Dual R s}
    (ha : Iterate E n s t a) (hv : E.tower n s t v) : a v = 0 := by
  induction n generalizing s t with
  | zero =>
    rw [Iterate] at ha
    rw [Extension.tower] at hv
    exact exact_eval ha hv.1
  | succ n ih =>
    obtain ⟨b,c,hb,hc,hn⟩ := ha
    obtain ⟨w,z,hw,hz,ht⟩ := hv
    rw [← hb.eval hw,← hc.eval hz]
    exact ih hn ht

theorem conilpotent [Fact p.Prime] {E : Extension U H e f}
    (h : LocallyNilpotent E) : E.Conilpotent := by
  intro s t v hv
  obtain ⟨a,ha,he⟩ := detect hv
  obtain ⟨n,hn⟩ := h s t a ha
  exact ⟨n,fun ht => one_ne_zero (he.symm.trans (iterate_eval E hn ht))⟩

variable {B C : Set (Op p)} {x : Op p} {l : ℕ}

theorem canonical_ops (R : Minimal M) (h : Cyclic A B C x l) :
    (∀ i, (cyclicExtension R h).first.x i = op (R.P i).toRepresentation x 1) ∧
    (∀ i, (cyclicExtension R h).second.x i = op (R.P i).toRepresentation x l) := by
  have transport (H K : Layer R) (eq : H = K)
      (F : Extension (red R B) K (shift x 1) (shift x l)) :
      let E : Extension (red R B) H (shift x 1) (shift x l) :=
        Eq.mpr (congrArg (fun J => Extension (red R B) J (shift x 1) (shift x l)) eq) F
      (∀ i, E.first.x i = F.first.x i) ∧ (∀ i, E.second.x i = F.second.x i) := by
    subst K
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  exact transport _ _ (h.eq_plus R)
    ⟨_,ofPair R B x 1 l (fun _ => lift_pair h.left _),
      ofPair R B x l 1 (fun _ => lift_pair h.right _)⟩

theorem tower_iff (E F : Extension U H e f)
    (h₁ : ∀ i, E.first.x i = F.first.x i) (h₂ : ∀ i, E.second.x i = F.second.x i)
    (n s : ℕ) (t : ℤ) (v : Chain R s) :
    E.tower n s t v ↔ F.tower n s t v := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    simp only [Extension.tower,h₁,h₂,ih]

theorem transfer (E F : Extension U H e f)
    (h₁ : ∀ i, E.first.x i = F.first.x i) (h₂ : ∀ i, E.second.x i = F.second.x i)
    (h : F.Conilpotent) : E.Conilpotent := by
  intro s t v hv
  obtain ⟨n,hn⟩ := h s t v hv
  exact ⟨n,fun ht => hn ((tower_iff E F h₁ h₂ n s t v).mp ht)⟩

theorem cocycle_iff {a : Dual R s} :
    Cocycle (red R C) s t a ↔ Cycle R C s t a := by
  exact and_congr Tor.cochain_project.symm Iff.rfl

theorem exact_iff {a : Dual R s} :
    Exact (red R C) t s a ↔ Boundary R C t s a := by
  cases s with
  | zero => rfl
  | succ i =>
    rw [Exact,Boundary]
    exact exists_congr fun _ => and_congr Tor.cochain_project.symm Iff.rfl

open MargolisLine.Cartan MilnorConvolutionSpec UniversalHomologySpec
open MilnorSpec (tower)
open scoped Classical
variable [Fact p.Prime]

variable {u k r : ℕ}

section CartanArgument
variable {S : Type*} [Ring S]

/-- Applying the total power to a relation with the top generator.
This works in the ungraded direct sum, so no extraction of individual
homogeneous components is required. -/
theorem advance (p : ℕ) (hp : 0 < p) (T : S →*₀ S)
    {a b c : S} {n : ℕ} (ha : T a = a^p) (hb : T b = c + b^p)
    (h : a^n * b = 0) : a^(n*p) * c = 0 := by
  have he := congrArg T h
  rw [map_mul,map_pow,ha,hb,map_zero,← pow_mul,Nat.mul_comm p n,mul_add] at he
  have hz : a^(n*p) * b^p = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [pow_mul,pow_succ (a^n),pow_succ' b,← mul_assoc,mul_assoc _ (a^n),h,
      mul_zero,zero_mul]
  rwa [hz,add_zero] at he

theorem propagate (p : ℕ) (hp : 0 < p) (T : S →*₀ S) (g : ℕ → S)
    (ht : ∀ i, T (g i) = g (i+1) + g i ^ p) (top : g (k+1) = 0)
    {j n : ℕ} (hj : j ≤ k) (h : g k ^ n * g j = 0) :
    g k ^ (n*p^(k-j)+1) = 0 := by
  have ha : T (g k) = g k ^ p := by rw [ht,top,zero_add]
  have step (d : ℕ) : g k ^ (n*p^d) * g (j+d) = 0 := by
    induction d with
    | zero => simpa using h
    | succ d ih =>
      rw [pow_succ p,mul_assoc n (p^d) p |>.symm,← Nat.add_assoc]
      exact advance p hp T ha (ht _) ih
  have he := step (k-j)
  rwa [Nat.add_sub_of_le hj,← pow_succ] at he

omit [Fact p.Prime] in
theorem square_case (T : S →*₀ S) (h : ℕ → S)
    (ht : ∀ i, T (h i) = h (i+1) + h i ^ 2) (top : h (k+1) = 0)
    (hu : u ≤ k) (rel : h k * h (k-u) = 0) : h k ^ (2^u+1) = 0 := by
  simpa [Nat.sub_sub_self hu] using propagate 2 (by decide) T h ht top
    (Nat.sub_le k u) (n := 1) (by simpa using rel)

omit [Fact p.Prime] in
theorem odd_case (hp : 0 < p) (T : S →*₀ S) (B : S → S)
    (h b : ℕ → S) (ht : ∀ i, T (b i) = b (i+1) + b i ^ p)
    (top : b (k+1) = 0) (last : h (k+1) = 0)
    (bz : B 0 = 0)
    (bh : ∀ i j, B (h i * h j) = b i * h (j+1) - h (i+1) * b j)
    (bb : ∀ j, B (b k * h j) = T (b k) * b j)
    (hu : 0 < u) (hk : u ≤ k) (rel : h k * h (k-u) = 0) :
    b k ^ (p^u+1) = 0 := by
  have q := congrArg B rel
  rw [bh,last,zero_mul,sub_zero,bz] at q
  have w := congrArg B q
  rw [bb,ht,top,zero_add,bz] at w
  have e := propagate p hp T b ht top (show k-u+1 ≤ k by omega) w
  rw [← pow_succ',show k-(k-u+1)+1 = u by omega] at e
  exact e

end CartanArgument

section Comparison
open Resolution
variable {N L : Representation A}

def Equivariant (C : Set (Op p)) {M N : Representation A}
    (F : V M →ₗ[ZMod p] V N) : Prop :=
  ∀ i ∈ C, ∀ v, F (M.act (basis p i) v) = N.act (basis p i) (F v)

theorem Equivariant.comp {F : V M →ₗ[ZMod p] V N} {G : V N →ₗ[ZMod p] V L}
    (hG : Equivariant C G) (hF : Equivariant C F) : Equivariant C (G.comp F) := by
  intro i hi v
  simp only [LinearMap.comp_apply,hF i hi,hG i hi]

/-- Lift a C-linear map out of A using a left C-basis. -/
theorem lift_alg (hc : FiniteHopf A C)
    (d : V M →ₗ[ZMod p] V N) (hd : Equivariant C d)
    (f : Alg p →ₗ[ZMod p] V N) (hf : Equivariant (M := Restriction.regular A) C f)
    (hr : ∀ v, f v ∈ range d) :
    ∃ g : Alg p →ₗ[ZMod p] V M, Equivariant (M := Restriction.regular A) C g ∧
      ∀ v, d (g v) = f v := by
  obtain ⟨J,y,_,E,_,he⟩ := freeness cartanDiagonal p Fact.out A C hc
  choose z hz using (show ∀ j, ∃ w, d w = f (y j) from fun j => hr _)
  let g := (lin (p := p) fun a : C × J =>
    M.act (basis p a.1.val) (z a.2)).comp E.symm.toLinearMap
  have eval (j : J) (v : Alg p) (hv : ∀ i, v i ≠ 0 → i ∈ C) :
      g (A.mul v (y j)) = M.act v (z j) := by
    apply Cartan.agree (g.comp (A.mul.flip (y j))) (M.act.flip (z j)) v
    intro i hi
    change g (A.mul (basis p i) (y j)) = M.act (basis p i) (z j)
    rw [← he ⟨i,hv i hi⟩ j]
    simp [g]
  have basic (i : C) (j : J) : g (E (basis p (i,j))) = M.act (basis p i.val) (z j) := by
    simp [g]
  refine ⟨g,?_,?_⟩
  · intro i hi v
    obtain ⟨w,rfl⟩ := E.surjective v
    apply on_basis (f := (g.comp (A.mul (basis p i))).comp E.toLinearMap)
      (g := (M.act (basis p i)).comp (g.comp E.toLinearMap)) _ w
    rintro ⟨b,j⟩
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [basic,he,← A.assoc]
    rw [eval _ _ (hc.2.2.1 i hi b.val b.property),M.assoc]
  · intro v
    obtain ⟨w,rfl⟩ := E.surjective v
    apply on_basis (f := d.comp (g.comp E.toLinearMap)) (g := f.comp E.toLinearMap) _ w
    rintro ⟨b,j⟩
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [basic,he,hd _ b.property,hz]
    exact (hf _ b.property _).symm

theorem lift_free (hc : FiniteHopf A C) (P : FreeTerm A)
    (d : V M →ₗ[ZMod p] V N) (hd : Equivariant C d)
    (f : V P.toRepresentation →ₗ[ZMod p] V N) (hf : Equivariant C f)
    (hr : ∀ v, f v ∈ range d) :
    ∃ g : V P.toRepresentation →ₗ[ZMod p] V M, Equivariant C g ∧
      ∀ v, d (g v) = f v := by
  have aux (j : P.G) := lift_alg hc d hd (f.comp (inc P j)) (by
    intro i hi v
    change f (P.act (A.mul (basis p i) v) _) = _
    rw [P.assoc,hf i hi]; rfl) (fun _ => hr _)
  choose L hl he using aux
  let g := lin (p := p) fun a : P.I =>
    L (P.idx.symm a).2 (basis p (P.idx.symm a).1)
  have eval (j : P.G) (v : Alg p) : g (inc P j v) = L j v := by
    apply on_basis (f := g.comp (inc P j)) (g := L j) _ v
    intro i
    rw [LinearMap.comp_apply,inc_basis]
    simp [g]
  refine ⟨g,?_,?_⟩
  · intro i hi v
    apply on_basis (f := g.comp (P.act (basis p i))) (g := (M.act (basis p i)).comp g) _ v
    intro a
    obtain ⟨⟨b,j⟩,rfl⟩ := P.idx.surjective a
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← inc_basis,
      show P.act (basis p i) (inc P j (basis p b)) =
        inc P j (A.mul (basis p i) (basis p b)) from (P.assoc _ _ _).symm,eval,eval]
    exact hl j i hi _
  · intro v
    apply on_basis (f := d.comp g) (g := f) _ v
    intro a
    obtain ⟨⟨b,j⟩,rfl⟩ := P.idx.surjective a
    rw [LinearMap.comp_apply,← inc_basis,eval,he]; rfl

variable {Q : Minimal N} {m : ℕ}

structure Comparison (C : Set (Op p)) (R : Minimal M) (Q : Minimal N) (s m : ℕ) where
  F : Chain R s →ₗ[ZMod p] Chain Q m
  equiv : Equivariant (M := (R.P s).toRepresentation) (N := (Q.P m).toRepresentation) C F
  lifts : ∀ v, F ((R.d s).f v) ∈ range (Q.d m).f

theorem Comparison.next (hc : FiniteHopf A C) (L : Comparison C R Q s m) :
    ∃ K : Comparison C R Q (s+1) (m+1), ∀ v, (Q.d m).f (K.F v) = L.F ((R.d s).f v) := by
  obtain ⟨g,hg,he⟩ := lift_free hc (R.P (s+1)) (Q.d m).f
    (fun _ _ => (Q.d m).equivariant _) (L.F.comp (R.d s).f)
    (L.equiv.comp (fun _ _ => (R.d s).equivariant _)) L.lifts
  refine ⟨⟨g,hg,?_⟩,he⟩
  intro v
  rw [Q.exact_s,LinearMap.mem_ker,he,LinearMap.comp_apply,dd,map_zero]

def Comparison.atDegree (L : Comparison C R Q s m) (t : ℤ) (v : Chain R s) :=
  L.F (part (R.P s).toRepresentation t v)

theorem Comparison.power (L : Comparison C R Q s m) (hx : x ∈ C) (l : ℕ)
    (v : Chain R s) :
    L.F (op (R.P s).toRepresentation x l v) = op (Q.P m).toRepresentation x l (L.F v) := by
  unfold op
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [pow_succ',pow_succ' ((Q.P m).act _),Module.End.mul_apply,Module.End.mul_apply,
      L.equiv x hx,ih]

theorem Comparison.pos (L : Comparison C R Q s m) (hB : B ⊆ C)
    {v : Chain R s} (hv : v ∈ Tor.pos (R.P s).toRepresentation B) :
    L.F v ∈ Tor.pos (Q.P m).toRepresentation B := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  | mem _ h =>
    obtain ⟨i,hi,hp,y,rfl⟩ := h
    exact Submodule.subset_span ⟨i,hi,hp,L.F y,(L.equiv i (hB hi) y).symm⟩

theorem Comparison.move (L : Comparison C R Q s m) (K : Comparison C R Q (s+1) (m+1))
    (hk : ∀ v, (Q.d m).f (K.F v) = L.F ((R.d s).f v))
    (hB : B ⊆ C) (hx : x ∈ C) {v : Chain R s} {w : Chain R (s+1)}
    (hw : (R.d s).f w - op (R.P s).toRepresentation x l v ∈ red R B s (t+shift x l))
    (a : ℤ) :
    (Q.d m).f (K.atDegree (t+shift x l) w) -
      op (Q.P m).toRepresentation x l (L.atDegree t v) ∈ red Q B m a := by
  rw [mem_red,map_sub,part_op,← part_map] at hw
  have hm := L.pos hB hw
  rw [map_sub,L.power hx,← hk] at hm
  rw [mem_red]
  exact part_in_pos hm a

/-- A tower on any resolution pairs trivially with the pullback of a
class killed by the corresponding power on another resolution. -/
theorem compare_eval (hc : FiniteHopf A C) (hB : B ⊆ C) (hx : x ∈ C)
    (h : Cyclic A B C x l) (L : Comparison C R Q s m)
    {a : Dual Q m} {q : ℤ} {v : Chain R s}
    (ha : Iterate (cyclicExtension Q h) n m q a)
    (hv : (cyclicExtension R h).tower n s t v)
    (hz : closed (red Q C) q m (L.atDegree t v)) : a (L.atDegree t v) = 0 := by
  induction n generalizing s m t q with
  | zero => exact exact_eval ha hz
  | succ n ih =>
    obtain ⟨b,c,hb,hc',hn⟩ := ha
    obtain ⟨w,z,hw,hz',ht⟩ := hv
    obtain ⟨K,hK⟩ := L.next hc
    obtain ⟨J,hJ⟩ := K.next hc
    rw [(canonical_ops R h).2] at hw
    rw [(canonical_ops R h).1] at hz'
    have hwQ := L.move K hK hB hx hw (q+shift x l)
    have hzQ := K.move J hJ hB hx hz' (q+shift x l+shift x 1)
    rw [← (canonical_ops Q h).2] at hwQ
    rw [← (canonical_ops Q h).1] at hzQ
    rw [← hb.eval hwQ,← hc'.eval hzQ]
    apply ih J hn ht
    let E := cyclicExtension Q h
    change (Q.d (m+1)).f _ ∈ red Q C (m+1) _
    simpa [E] using (red Q C (m+1) (q+shift x l+shift x 1)).add_mem
      (E.first.le _ _ hzQ) (E.first.into _ _ (K.atDegree (t+shift x l) w))

/-- It is enough to kill the unit in the cohomology with trivial coefficients.
The comparison starts at the filtration of the detected class and only
uses projectivity over C. No degree hypothesis on its lifts is needed. -/
theorem unit_reduction (hc : FiniteHopf A C) (hB : B ⊆ C) (hx : x ∈ C)
    (h : Cyclic A B C x l) (Q : Minimal N) (ε : V N ≃ₗ[ZMod p] ZMod p)
    (triv : ∀ i ∈ C, 0 < i.1 → ∀ w, N.act (basis p i) w = 0)
    (hn : Iterate (cyclicExtension Q h) n 0 0 (ε.toLinearMap.comp Q.aug.f))
    (R : Minimal M) : (cyclicExtension R h).Conilpotent := by
  intro s t v hv
  obtain ⟨a,ha,he⟩ := detect hv
  have hco := (cocycle_iff.mp ha).1
  let f := ε.symm.toLinearMap.comp a
  have hf : Equivariant (M := (R.P s).toRepresentation) (N := N) C f := by
    intro i hi w
    by_cases hp : 0 < i.1
    · rw [triv i hi hp]
      simp [f,hco.2 i hi hp]
    · rw [op_zero Fact.out i (by omega),(R.P s).unit,N.unit]
  obtain ⟨F,hF,hg⟩ := lift_free hc (R.P s) Q.aug.f
    (fun _ _ => Q.aug.equivariant _) f hf (fun _ => Q.onto _)
  have hl : ∀ w, F ((R.d s).f w) ∈ range (Q.d 0).f := by
    intro w
    rw [Q.exact₀,LinearMap.mem_ker,hg]
    simp [f,ha.2 w]
  let L : Comparison C R Q s 0 := ⟨F,hF,hl⟩
  refine ⟨n,fun ht => ?_⟩
  have hz := compare_eval hc hB hx h L hn ht trivial
  change ε (Q.aug.f (F (part (R.P s).toRepresentation t v))) = 0 at hz
  rw [hg] at hz
  change ε (ε.symm (a _)) = 0 at hz
  rw [ε.apply_symm_apply,Relative.eval_part hco,he] at hz
  exact one_ne_zero hz
end Comparison

def scalar (A : Steenrod p) : Representation A where
  I := Unit
  deg _ := 0
  act := (Finsupp.lapply (oneOp p)).smulRight LinearMap.id
  unit v := by simp [basis]
  assoc a b v := by
    have eq : A.mul a b (oneOp p) = a (oneOp p) * b (oneOp p) := by
      simpa [idx_zero] using mul_idx A 0 0 a b
    simp [eq,mul_smul]
    exact smul_comm _ _ _
  graded i j k h := by
    by_cases e : i = oneOp p
    · subst i; simp [oneOp]
    · simp [basis,Ne.symm e] at h

def scalarEquiv (A : Steenrod p) : V (scalar A) ≃ₗ[ZMod p] ZMod p where
  toFun v := v ()
  invFun c := Finsupp.single () c
  left_inv v := by ext i; cases i; exact Finsupp.single_eq_same
  right_inv c := Finsupp.single_eq_same
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem scalar_trivial (A : Steenrod p) (i : Op p) (hi : 0 < i.1)
    (w : V (scalar A)) : (scalar A).act (basis p i) w = 0 := by
  have hn : i ≠ oneOp p := fun e => hi.ne' (congrArg Sigma.fst e)
  change basis p i (oneOp p) • w = 0
  simp [basis,Ne.symm hn]

theorem scalar_cycle (Q : Minimal (scalar A)) (C : Set (Op p)) :
    Cocycle (red Q C) 0 0 ((scalarEquiv A).toLinearMap.comp Q.aug.f) := by
  rw [cocycle_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj
    rw [LinearMap.comp_apply]
    have h : Q.aug.f (basis p j) = 0 := by
      ext i
      by_contra hn
      exact hj (Q.aug.graded j i hn).symm
    rw [h,map_zero]
  · intro i _ hi v
    rw [LinearMap.comp_apply,Q.aug.equivariant,scalar_trivial _ i hi,map_zero]
  · intro v
    have h : (Q.d 0).f v ∈ ker Q.aug.f := Q.exact₀ ▸ (show (Q.d 0).f v ∈
        range (Q.d 0).f from ⟨v,rfl⟩)
    rw [LinearMap.comp_apply,show Q.aug.f _ = 0 from h,map_zero]

/-- Remaining scalar cohomology statement. The iterate starts at the
augmentation and has cohomological degree two per period. -/
def UnitNilpotence : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {A : Steenrod p} {C : Set (Op p)} {x : Op p} {u k : ℕ},
    FiniteHopf A C → Selected A C x p → 0 < u → u ≤ k →
    x.2.val = (List.replicate (p^k) u,[]) →
    ∀ h : Cyclic A (Exterior.rest C x) C x (p-1),
    ∃ (Q : Minimal (scalar A)) (n : ℕ),
      Iterate (cyclicExtension Q h) n 0 0 ((scalarEquiv A).toLinearMap.comp Q.aug.f)

theorem reduction (hn : UnitNilpotence) : MargolisNilpotenceSpec.result := by
  intro p hp A C x r hc hs M _ D _ _ _ R u k hu hk hx hr h E h₁ h₂
  subst r
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q,n,hq⟩ := hn hc hs hu hk hx h
  apply transfer E (cyclicExtension R h)
    (fun i => (h₁ i).trans ((canonical_ops R h).1 i).symm)
    (fun i => (h₂ i).trans ((canonical_ops R h).2 i).symm)
  exact unit_reduction hc (fun _ hi => hi.1) hs.1 h Q (scalarEquiv A)
    (fun i _ hi => scalar_trivial A i hi) hq R


section WellDefined
variable {S : Step U H I e} {a a' : Dual R s} {b b' : Dual R (s+1)}

theorem Connect.sub (h : Connect S s t a b) (h' : Connect S s t a' b') :
    Connect S s t (a-a') (b-b') := by
  obtain ⟨g,hg,rfl,rfl⟩ := h
  obtain ⟨k,hk,rfl,rfl⟩ := h'
  refine ⟨g-k,?_,rfl,rfl⟩
  intro v hv
  rw [LinearMap.mem_ker,LinearMap.sub_apply,show g v = 0 from hg hv,
    show k v = 0 from hk hv,sub_zero]

omit [Fact p.Prime] in
theorem Connect.of_zero (h : Connect S s t 0 b) : Exact H (t+e) (s+1) b := by
  obtain ⟨g,hg,he,rfl⟩ := h
  refine ⟨g,?_,rfl⟩
  rw [S.image]
  refine sup_le hg ?_
  rintro _ ⟨v,rfl⟩
  exact LinearMap.congr_fun he.symm v

theorem Connect.exact (h : Connect S s t a b) (ha : Exact I t s a) :
    Exact H (t+e) (s+1) b := by
  cases s with
  | zero =>
    change a = 0 at ha
    subst a
    exact h.of_zero
  | succ i =>
    obtain ⟨g,hg,rfl⟩ := ha
    obtain ⟨_,k,hk,hgk,_⟩ := extend_along S hg
    have hh : Connect S (i+1) t (g.comp (R.d i).f) 0 := by
      refine ⟨k.comp (R.d i).f,fun v hv => hk (S.stable i _ v hv),?_,?_⟩
      · ext v
        simp only [LinearMap.comp_apply,S.commute,hgk]
      · ext v
        simp only [LinearMap.comp_apply,dd,map_zero,LinearMap.zero_apply]
    have hz := h.sub hh
    rw [sub_self,sub_zero] at hz
    exact hz.of_zero

theorem Connect.congr (h : Connect S s t a b) (h' : Connect S s t a' b')
    (ha : Exact I t s (a-a')) : Exact H (t+e) (s+1) (b-b') :=
  (h.sub h').exact ha

end WellDefined

/-- To pass from a ring calculation to the chain obstruction it suffices
to identify one period with left multiplication on the graded classes.
No coherent choice of representatives for the iterates is needed. -/
theorem iterate_of_power {S : Type*} [Ring S] (E : Extension U H e f)
    (cl : ∀ i : ℕ, ℤ → Dual R i → S) (y : S)
    (detects : ∀ i q a, Cocycle H i q a → cl i q a = 0 → Exact H q i a)
    (action : ∀ i q a b c, Cocycle H i q a → Connect E.second i q a b →
      Connect E.first (i+1) (q+f) b c → cl (i+2) (q+f+e) c = y * cl i q a)
    {a : Dual R s} (ha : Cocycle H s t a) (hn : y^n * cl s t a = 0) :
    Iterate E n s t a := by
  induction n generalizing s t with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact detects _ _ _ ha hn
  | succ n ih =>
    obtain ⟨b,hb⟩ := connect_exists E.second ha
    obtain ⟨c,hc⟩ := connect_exists E.first (hb.cocycle ha)
    refine ⟨b,c,hb,hc,ih (hc.cocycle (hb.cocycle ha)) ?_⟩
    rw [action s t a b c ha hb hc,← mul_assoc,← pow_succ]
    exact hn


namespace Bar
open Resolution Restriction
set_option maxHeartbeats 700000

/-- Coordinates for a free left C-module, with just the dual universal
property needed for pulling back bar cochains. -/
structure Frame (C : Set (Op p)) (P : FreeTerm A) where
  J : Type
  gen : J → V P.toRepresentation
  build : (Op p → J → ZMod p) → Relative.Dual P
  eval : ∀ f i, i ∈ C → ∀ j, build f (P.act (basis p i) (gen j)) = f i j
  uniq : ∀ a b : Relative.Dual P, (∀ i ∈ C, ∀ j,
    a (P.act (basis p i) (gen j)) = b (P.act (basis p i) (gen j))) → a = b

theorem frame_exists (hc : FiniteHopf A C) (P : FreeTerm A) : Nonempty (Frame C P) := by
  obtain ⟨J,y,_,E,_,he⟩ := freeness cartanDiagonal p Fact.out A C hc
  let gen (z : J × P.G) := inc P z.2 (y z.1)
  let L (f : Op p → J × P.G → ZMod p) (g : P.G) :=
    (lin (p := p) fun a : C × J => f a.1.val (a.2,g)).comp E.symm.toLinearMap
  let build (f : Op p → J × P.G → ZMod p) :=
    lin (p := p) fun a : P.I => L f (P.idx.symm a).2 (basis p (P.idx.symm a).1)
  have ev (f) (g : P.G) (v : Alg p) : build f (inc P g v) = L f g v := by
    apply on_basis (f := (build f).comp (inc P g)) (g := L f g) _ v
    intro i
    rw [LinearMap.comp_apply,inc_basis]
    simp [build]
  have eg (i : C) (j : J) (g : P.G) :
      inc P g (E (basis p (i,j))) = P.act (basis p i.val) (gen (j,g)) := by
    rw [he]; exact P.assoc _ _ _
  refine ⟨⟨J × P.G,gen,build,?_,?_⟩⟩
  · rintro f i hi ⟨j,g⟩
    rw [← eg ⟨i,hi⟩ j g,ev]
    simp [L]
  · intro a b h
    apply LinearMap.ext
    apply on_basis
    intro z
    obtain ⟨⟨i,g⟩,rfl⟩ := P.idx.surjective z
    rw [← inc_basis]
    obtain ⟨w,hw⟩ := E.surjective (basis p i)
    rw [← hw]
    apply on_basis (f := a.comp ((inc P g).comp E.toLinearMap))
      (g := b.comp ((inc P g).comp E.toLinearMap)) _ w
    rintro ⟨q,j⟩
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,eg,h _ q.property]

abbrev Form (p : ℕ) := List (Op p) → ZMod p
def cut (i : Op p) : Form p →ₗ[ZMod p] Form p :=
  LinearMap.funLeft (ZMod p) (ZMod p) (List.cons i)

def eps (p : ℕ) : Alg p →ₗ[ZMod p] ZMod p := Finsupp.lapply (oneOp p)

def entry (f : Form p) (w : List (Op p)) : Alg p →ₗ[ZMod p] ZMod p :=
  lin fun i => f (i::w)

/-- Unnormalized bar coboundary with free first entry. Degree n means
n+1 arguments including the coefficient of the leading free generator. -/
def δ (A : Steenrod p) (f : Form p) : Form p
  | [] => 0
  | [i] => eps p (basis p i) * f []
  | i::j::w => entry f w (A.mul (basis p i) (basis p j)) - δ A (cut i f) (j::w)

def left (A : Steenrod p) (i : Op p) (f : Form p) : Form p
  | [] => 0
  | j::w => entry f w (A.mul (basis p i) (basis p j))

variable {Q : Minimal (scalar A)}

abbrev Frames (Q : Minimal (scalar A)) (C : Set (Op p)) := ∀ s, Frame C (Q.P s)
abbrev aug (Q : Minimal (scalar A)) := (scalarEquiv A).toLinearMap.comp Q.aug.f

def pull (T : Frames Q C) : ∀ s : ℕ, Form p → Dual Q s
  | 0, f => (T 0).build fun i j => f [i] * aug Q ((T 0).gen j)
  | s+1, f => (T (s+1)).build fun i j =>
      pull T s (cut i f) ((Q.d s).f ((T (s+1)).gen j))

variable (T : Frames Q C)

theorem pull_zero (f : Form p) {i : Op p} (hi : i ∈ C) (j : (T 0).J) :
    pull T 0 f ((Q.P 0).act (basis p i) ((T 0).gen j)) =
      f [i] * aug Q ((T 0).gen j) := by
  rw [pull,(T 0).eval _ _ hi]

theorem pull_succ (f : Form p) {i : Op p} (hi : i ∈ C) (j : (T (s+1)).J) :
    pull T (s+1) f ((Q.P (s+1)).act (basis p i) ((T (s+1)).gen j)) =
      pull T s (cut i f) ((Q.d s).f ((T (s+1)).gen j)) := by
  rw [pull,(T (s+1)).eval _ _ hi]

def pullLin (s : ℕ) : Form p →ₗ[ZMod p] Dual Q s where
  toFun := pull T s
  map_add' := by
    intro f g
    induction s generalizing f g with
    | zero =>
      apply (T 0).uniq
      intro i hi j
      rw [LinearMap.add_apply,pull_zero T _ hi,pull_zero T _ hi,pull_zero T _ hi,
        Pi.add_apply,add_mul]
    | succ n ih =>
      apply (T (n+1)).uniq
      intro i hi j
      simp only [LinearMap.add_apply,pull_succ T _ hi,map_add,ih]
  map_smul' := by
    intro a f
    induction s generalizing f with
    | zero =>
      apply (T 0).uniq
      intro i hi j
      simp only [LinearMap.smul_apply,pull_zero T _ hi,Pi.smul_apply,
        RingHom.id_apply,smul_eq_mul,mul_assoc]
    | succ n ih =>
      apply (T (n+1)).uniq
      intro i hi j
      simp only [LinearMap.smul_apply,pull_succ T _ hi,map_smul,ih,RingHom.id_apply]

def Agree (C : Set (Op p)) (n : ℕ) (f g : Form p) : Prop :=
  ∀ w, w.length = n → (∀ i ∈ w, i ∈ C) → f w = g w

theorem pull_congr {f g : Form p} (h : Agree C (s+1) f g) :
    pull T s f = pull T s g := by
  induction s generalizing f g with
  | zero =>
    apply (T 0).uniq
    intro i hi j
    rw [pull_zero T _ hi,pull_zero T _ hi,h [i] rfl (by simpa)]
  | succ n ih =>
    apply (T (n+1)).uniq
    intro i hi j
    rw [pull_succ T _ hi,pull_succ T _ hi]
    have e : Agree C (n+1) (cut i f) (cut i g) := by
      intro w hw hm
      exact h (i::w) (by simp [hw]) (by simp [hi]; exact hm)
    rw [ih e]

def linearCut (f : Form p) : Alg p →ₗ[ZMod p] Form p :=
  lin fun i => cut i f

theorem linearCut_apply (f : Form p) (z : Alg p) (w : List (Op p)) :
    linearCut f z w = entry f w z := by
  apply on_basis (f := (LinearMap.proj w).comp (linearCut f)) (g := entry f w) _ z
  intro i
  simp [linearCut,entry,cut]

theorem pull_act_zero (f : Form p) {z : Alg p} (hz : z ∈ Selected.space C)
    (j : (T 0).J) :
    pull T 0 f ((Q.P 0).act z ((T 0).gen j)) = entry f [] z * aug Q ((T 0).gen j) := by
  apply Cartan.agree ((pull T 0 f).comp ((Q.P 0).act.flip ((T 0).gen j)))
    ((entry f []).smulRight (aug Q ((T 0).gen j))) z
  intro i hi
  simp only [LinearMap.comp_apply,LinearMap.flip_apply,LinearMap.smulRight_apply,
    pull_zero T _ (hz i hi),entry,lin_basis,smul_eq_mul]

theorem pull_act_succ (f : Form p) {z : Alg p} (hz : z ∈ Selected.space C)
    (j : (T (s+1)).J) :
    pull T (s+1) f ((Q.P (s+1)).act z ((T (s+1)).gen j)) =
      pull T s (linearCut f z) ((Q.d s).f ((T (s+1)).gen j)) := by
  apply Cartan.agree ((pull T (s+1) f).comp ((Q.P (s+1)).act.flip ((T (s+1)).gen j)))
    (((pullLin T s).comp (linearCut f)).flip ((Q.d s).f ((T (s+1)).gen j))) z
  intro i hi
  simp only [LinearMap.comp_apply,LinearMap.flip_apply,pull_succ T _ (hz i hi),linearCut,lin_basis]
  rfl

theorem pull_left (hc : FiniteHopf A C) {i : Op p} (hi : i ∈ C) (f : Form p)
    (v : Chain Q s) :
    pull T s (left A i f) v = pull T s f ((Q.P s).act (basis p i) v) := by
  suffices pull T s (left A i f) = (pull T s f).comp ((Q.P s).act (basis p i)) from
    LinearMap.congr_fun this v
  apply (T s).uniq
  intro a ha j
  have hm : A.mul (basis p i) (basis p a) ∈ Selected.space C := hc.2.2.1 i hi a ha
  rw [LinearMap.comp_apply,← (Q.P s).assoc]
  cases s with
  | zero =>
    rw [pull_zero T _ ha,pull_act_zero T _ hm]
    rfl
  | succ n =>
    rw [pull_succ T _ ha,pull_act_succ T _ hm]
    have e : cut a (left A i f) = linearCut f (A.mul (basis p i) (basis p a)) := by
      funext w
      rw [linearCut_apply]
      rfl
    rw [e]

theorem pull_delta (hc : FiniteHopf A C) (f : Form p) :
    pull T (s+1) (δ A f) = (pull T s f).comp (Q.d s).f := by
  induction s generalizing f with
  | zero =>
    apply (T 1).uniq
    intro i hi j
    rw [pull_succ T _ hi,LinearMap.comp_apply,(Q.d 0).equivariant,← pull_left T hc hi]
    have h : pull T 0 (cut i (δ A f)) = pull T 0 (left A i f) - f [i] • aug Q := by
      apply (T 0).uniq
      intro a ha g
      rw [LinearMap.sub_apply,LinearMap.smul_apply,pull_zero T _ ha,pull_zero T _ ha]
      have eau (v : Chain Q 0) :
          aug Q ((Q.P 0).act (basis p a) v) = eps p (basis p a) * aug Q v := by
        unfold aug
        rw [LinearMap.comp_apply,Q.aug.equivariant]
        change (scalarEquiv A) (eps p (basis p a) • Q.aug.f v) = _
        rw [map_smul]; rfl
      rw [eau]
      change (entry f [] _ - eps p (basis p a) * f [i]) * _ = entry f [] _ * _ - _ * _
      ring
    rw [h,LinearMap.sub_apply,LinearMap.smul_apply,(scalar_cycle Q C).2,smul_zero,sub_zero]
  | succ n ih =>
    apply (T (n+2)).uniq
    intro i hi j
    rw [pull_succ T _ hi,LinearMap.comp_apply,(Q.d (n+1)).equivariant,← pull_left T hc hi]
    have e : pull T (n+1) (cut i (δ A f)) =
        pull T (n+1) (left A i f) - pull T (n+1) (δ A (cut i f)) := by
      change _ = pullLin T (n+1) _ - pullLin T (n+1) _
      rw [← map_sub]
      apply pull_congr T
      intro w hw _
      cases w with
      | nil => simp at hw
      | cons a w => change δ A f (i::a::w) = _; rw [δ]; rfl
    rw [e,ih,LinearMap.sub_apply,LinearMap.comp_apply,dd,map_zero,sub_zero]

abbrev Func (p : ℕ) := Alg p →ₗ[ZMod p] ZMod p
abbrev Pairing (p : ℕ) := Alg p →ₗ[ZMod p] Func p

def pre (G : Func p) (f : Form p) : Form p
  | [] => 0
  | i::w => G (basis p i) * f w

def pair (H : Pairing p) (f : Form p) : Form p
  | i::j::w => H (basis p i) (basis p j) * f w
  | _ => 0

theorem entry_pre (G : Func p) (f : Form p) (w : List (Op p)) (z : Alg p) :
    entry (pre G f) w z = G z * f w := by
  apply on_basis (f := entry (pre G f) w) (g := G.smulRight (f w)) _ z
  intro i
  rw [entry,lin_basis]; rfl

theorem entry_pair (H : Pairing p) (f : Form p) (w : List (Op p)) (i : Op p) (z : Alg p) :
    entry (pair H f) (i::w) z = H z (basis p i) * f w := by
  apply on_basis (f := entry (pair H f) (i::w))
    (g := (H.flip (basis p i)).smulRight (f w)) _ z
  intro j
  rw [entry,lin_basis]; rfl

theorem entry_add (f g : Form p) (w : List (Op p)) (z : Alg p) :
    entry (f+g) w z = entry f w z + entry g w z := by
  apply on_basis (f := entry (f+g) w) (g := entry f w + entry g w) _ z
  intro i
  simp [entry]

theorem delta_add (A : Steenrod p) (f g : Form p) (w : List (Op p)) :
    δ A (f+g) w = δ A f w + δ A g w := by
  induction w generalizing f g with
  | nil => simp [δ]
  | cons i w ih =>
    cases w with
    | nil => simp [δ,mul_add]
    | cons j w =>
      rw [δ,δ,δ,entry_add,map_add,ih]
      abel

theorem entry_smul (a : ZMod p) (f : Form p) (w : List (Op p)) (z : Alg p) :
    entry (a • f) w z = a * entry f w z := by
  apply on_basis (f := entry (a • f) w) (g := a • entry f w) _ z
  intro i
  simp [entry]

theorem δ_smul (a : ZMod p) (f : Form p) (w : List (Op p)) :
    δ A (a • f) w = a * δ A f w := by
  induction w generalizing f with
  | nil => simp [δ]
  | cons i w ih =>
    cases w with
    | nil => simp [δ]; ring
    | cons j w =>
      rw [δ,δ,entry_smul,map_smul,ih,mul_sub]

theorem δ_pre (G : Func p) (f : Form p) (i j : Op p) (w : List (Op p)) :
    δ A (pre G f) (i::j::w) =
      G (A.mul (basis p i) (basis p j)) * f w - G (basis p i) * δ A f (j::w) := by
  rw [δ,entry_pre,show cut i (pre G f) = G (basis p i) • f by rfl,δ_smul]

theorem δ_pair (H : Pairing p) (f : Form p) (i j k : Op p) (w : List (Op p)) :
    δ A (pair H f) (i::j::k::w) =
      H (A.mul (basis p i) (basis p j)) (basis p k) * f w -
        (H (basis p i) (A.mul (basis p j) (basis p k)) * f w -
          H (basis p i) (basis p j) * δ A f (k::w)) := by
  rw [δ,entry_pair,show cut i (pair H f) = pre (H (basis p i)) f by
    funext z; cases z <;> rfl,δ_pre]

def Closed (A : Steenrod p) (C : Set (Op p)) (n : ℕ) (f : Form p) :=
  Agree C (n+1) (δ A f) (pre (eps p) f)

/-- The two coefficient lifts in the periodic resolution. In the
truncated polynomial quotient G picks out the top monomial, H records
the carry from multiplying two monomials. -/
structure Carry (A : Steenrod p) (B : Set (Op p)) (x : Op p) (l : ℕ) where
  G : Func p
  H : Pairing p
  Gker : Selected.P A B ≤ ker G
  Hker : Selected.P A B ≤ ker H
  top : ∀ z, G ((Selected.L A x ^ l) z) = eps p z
  lower : ∀ z a, H (Selected.L A x z) a = G (A.mul z a) - G z * eps p a
  norm : H (basis p (oneOp p)) = 0

theorem eps_mul (A : Steenrod p) (a b : Alg p) :
    eps p (A.mul a b) = eps p a * eps p b := by
  simpa [idx_zero,eps] using mul_idx A 0 0 a b

theorem eps_zero {i : Op p} (hi : 0 < i.1) : eps p (basis p i) = 0 := by
  have ne : oneOp p ≠ i := fun e => hi.ne (congrArg Sigma.fst e)
  simp [eps,basis,ne]

theorem eps_pos (A : Steenrod p) (B : Set (Op p)) : Selected.P A B ≤ ker (eps p) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,_,hi,v,rfl⟩
  change eps p (A.mul (basis p i) v) = 0
  rw [eps_mul,eps_zero hi,zero_mul]

theorem right_pos {v : Alg p} (hv : v ∈ Selected.P A B) (a : Alg p) :
    A.mul v a ∈ Selected.P A B := by
  suffices Selected.P A B ≤ (Selected.P A B).comap (A.mul.flip a) from this hv
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,hp,w,rfl⟩
  change A.mul (A.mul (basis p i) w) a ∈ Selected.P A B
  rw [A.assoc]
  exact Submodule.subset_span ⟨i,hi,hp,_,rfl⟩

theorem factor_pair {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y]
    (g : Alg p →ₗ[ZMod p] Y) (f : Pairing p) (h : ker g ≤ ker f) :
    ∃ k : Y →ₗ[ZMod p] Func p, f = k.comp g := by
  obtain ⟨r,hr⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨k,hk⟩ := (f.comp r).exists_extend
  refine ⟨k,LinearMap.ext fun a => ?_⟩
  have he : g (r (g.rangeRestrict a)) = g a :=
    congrArg Subtype.val (LinearMap.congr_fun hr (g.rangeRestrict a))
  have hz := h (show a - r (g.rangeRestrict a) ∈ ker g by
    rw [LinearMap.mem_ker,map_sub,he,sub_self])
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at hz
  exact hz.trans (LinearMap.congr_fun hk (g.rangeRestrict a)).symm

theorem carry_with_top (h : Cyclic A B C x l) (hx : 0 < x.1) (G : Func p)
    (gker : Selected.P A B ≤ ker G)
    (top : ∀ z, G ((Selected.L A x ^ l) z) = eps p z) :
    ∃ D : Carry A B x l, D.G = G := by
  let q := (Selected.P A B).mkQ
  let X := Selected.L A x
  change ∀ z, G ((X ^ l) z) = eps p z at top
  let D : Pairing p := {
    toFun := fun z => G.comp (A.mul z) - G z • eps p
    map_add' := by intro u v; ext w; simp [add_mul]; ring
    map_smul' := by intro c u; ext w; simp [mul_sub,mul_assoc] }
  have hd (z a : Alg p) : D z a = G (A.mul z a) - G z * eps p a := rfl
  have hD : ker (q.comp X) ≤ ker D := by
    intro z hz
    have hm := (h.left z).mp ((Submodule.Quotient.mk_eq_zero _).mp hz)
    obtain ⟨v,hv,_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hm
    rw [LinearMap.mem_ker,map_add]
    change D v + D ((X ^ l) w) = 0
    have mul (a : Alg p) (n : ℕ) : A.mul ((X ^ n) w) a = (X ^ n) (A.mul w a) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply]
        exact (A.assoc _ _ _).trans (congrArg X ih)
    apply LinearMap.ext; intro a
    rw [LinearMap.add_apply,hd,hd,show G v = 0 from gker hv,
      show G (A.mul v a) = 0 from gker (right_pos hv a),mul,top,top,eps_mul]
    simp
  obtain ⟨k,hk⟩ := factor_pair _ _ hD
  let H := k.comp q
  let e := basis p (oneOp p)
  refine ⟨⟨G,H - (eps p).smulRight (H e),gker,?_,top,?_,?_⟩,rfl⟩
  · intro v hv
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smulRight_apply,
      show eps p v = 0 from eps_pos A B hv,zero_smul,sub_zero]
    change k (q v) = 0
    rw [show q v = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hv,map_zero]
  · intro z a
    rw [LinearMap.sub_apply,LinearMap.smulRight_apply,
      show eps p (Selected.L A x z) = 0 from Selected.L_zero hx z,zero_smul,sub_zero]
    exact (LinearMap.congr_fun (LinearMap.congr_fun hk z) a).symm
  · rw [LinearMap.sub_apply,LinearMap.smulRight_apply,
      show eps p (basis p (oneOp p)) = 1 by simp [eps,basis],one_smul,sub_self]

theorem carry_exists (h : Cyclic A B C x l) (hx : 0 < x.1) :
    Nonempty (Carry A B x l) := by
  let q := (Selected.P A B).mkQ
  let X := Selected.L A x
  have hk : ker (q.comp (X ^ l)) ≤ ker (eps p) := by
    intro v hv
    apply eps_pos A C
    rw [Selected.P,h.generated]
    exact (h.right v).mp ((Submodule.Quotient.mk_eq_zero _).mp hv)
  obtain ⟨g,hg⟩ := Tor.factor_linear _ _ hk
  let G := g.comp q
  have gker : Selected.P A B ≤ ker G := by
    intro v hv
    change g (q v) = 0
    rw [show q v = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hv,map_zero]
  have top (z : Alg p) : G ((X ^ l) z) = eps p z := (LinearMap.congr_fun hg z).symm
  obtain ⟨D,_⟩ := carry_with_top h hx G gker top
  exact ⟨D⟩

variable (D : Carry A B x l)

theorem Carry.cocycle (h : Cyclic A B C x l) {i : Op p} (hi : i ∈ C)
    (a b : Alg p) :
    D.H (A.mul (basis p i) a) b - D.H (basis p i) (A.mul a b) +
      D.H (basis p i) a * eps p b = eps p (basis p i) * D.H a b := by
  by_cases he : i = oneOp p
  · subst i
    rw [(A.unit a).1,D.norm]
    simp [eps,basis]
  have hp : 0 < i.1 := Nat.pos_of_ne_zero fun e => he (op_zero Fact.out i e)
  have hm : basis p i ∈ Tor.pos (regular A) C :=
    Submodule.subset_span ⟨i,hi,hp,basis p (oneOp p),(A.unit _).2⟩
  rw [h.generated] at hm
  obtain ⟨v,hv,_,⟨w,rfl⟩,eq⟩ := Submodule.mem_sup.mp hm
  change v + Selected.L A x w = basis p i at eq
  rw [eps_zero hp,zero_mul,← eq,map_add,LinearMap.add_apply,map_add,
    show D.H (A.mul v a) = 0 from D.Hker (right_pos hv a),
    map_add D.H v,show D.H v = 0 from D.Hker hv,zero_add,zero_add,
    show A.mul (Selected.L A x w) a = Selected.L A x (A.mul w a) from A.assoc _ _ _,
    D.lower,D.lower,D.lower,A.assoc,eps_mul]
  ring

theorem Carry.closed (h : Cyclic A B C x l) {f : Form p} (hf : Closed A C n f) :
    Closed A C (n+2) (pair D.H f) := by
  intro w hw hm
  match w with
  | i::j::k::w =>
    have he := hf (k::w) (by simp at hw; simp; omega) (fun z hz => hm z (by simp [hz]))
    rw [pre] at he
    rw [δ_pair,he,pre,pair,← mul_assoc (eps p _),← D.cocycle h (hm i (by simp))]
    ring
  | [] | [_] | [_,_] => simp at hw

theorem pull_pow (hc : FiniteHopf A C) (hx : x ∈ C) (G : Func p) (f : Form p)
    (v : Chain Q s) (n : ℕ) :
    pull T s (pre G f) (op (Q.P s).toRepresentation x n v) =
      pull T s (pre (G.comp (Selected.L A x ^ n)) f) v := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    have hl : left A x (pre G f) = pre (G.comp (Selected.L A x)) f := by
      funext w
      cases w with
      | nil => rfl
      | cons i w => rw [left,entry_pre]; rfl
    unfold op
    rw [pow_succ',Module.End.mul_apply,← pull_left T hc hx,hl,pow_succ' (Selected.L A x)]
    exact ih _

theorem pull_kill (hc : FiniteHopf A C) (hB : B ⊆ C) {f : Form p}
    (h : ∀ i ∈ B, 0 < i.1 → ∀ j w, j ∈ C → w.length = s → (∀ a ∈ w, a ∈ C) →
      entry f w (A.mul (basis p i) (basis p j)) = 0) :
    Tor.pos (Q.P s).toRepresentation B ≤ ker (pull T s f) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,hp,v,rfl⟩
  change pull T s f ((Q.P s).act (basis p i) v) = 0
  rw [← pull_left T hc (hB hi)]
  have e : Agree C (s+1) (left A i f) 0 := by
    rintro (_ | ⟨j,w⟩) hw hm
    · simp at hw
    · exact h i hi hp j w (hm j (by simp)) (by simpa using hw)
        (fun a ha => hm a (by simp [ha]))
  rw [pull_congr T e,show pull T s 0 = 0 from map_zero (pullLin T s)]
  rfl

def projected (T : Frames Q C) (s : ℕ) (t : ℤ) (f : Form p) : Dual Q s :=
  (pull T s f).comp (part (Q.P s).toRepresentation t)

theorem proj_kill {f : Form p} (h : Tor.pos (Q.P s).toRepresentation B ≤ ker (pull T s f)) :
    red Q B s t ≤ ker (projected T s t f) := fun v hv => h ((mem_red v).mp hv)

theorem proj_delta (hc : FiniteHopf A C) (f : Form p) (s : ℕ) (t : ℤ) :
    projected T (s+1) t (δ A f) = (projected T s t f).comp (Q.d s).f := by
  apply LinearMap.ext
  intro v
  simp only [projected,pull_delta T hc,LinearMap.comp_apply,part_map]

theorem proj_congr {f g : Form p} (h : Agree C (s+1) f g) :
    projected T s t f = projected T s t g := by
  rw [projected,projected,pull_congr T h]

theorem first_lift (hc : FiniteHopf A C) (hB : B ⊆ C) (hx : x ∈ C)
    (h : Cyclic A B C x l) (f : Form p) (s : ℕ) (t : ℤ) :
    Connect (cyclicExtension Q h).second s t (projected T s t (pre (eps p) f))
      (projected T (s+1) (t+Periodic.shift x l) (δ A (pre D.G f))) := by
  refine ⟨projected T s (t+Periodic.shift x l) (pre D.G f),proj_kill T
    (pull_kill T hc hB ?_),?_,proj_delta T hc _ _ _⟩
  · intro i hi hp j w _ _ _
    have hz : D.G (A.mul (basis p i) (basis p j)) = 0 :=
      D.Gker (Submodule.subset_span ⟨i,hi,hp,_,rfl⟩)
    rw [entry_pre,hz,zero_mul]
  · apply LinearMap.ext; intro v
    have e : D.G.comp (Selected.L A x ^ l) = eps p := LinearMap.ext D.top
    rw [LinearMap.comp_apply,(canonical_ops Q h).2,projected,projected,
      LinearMap.comp_apply,LinearMap.comp_apply,part_op,pull_pow T hc hx,e]

theorem second_lift (hc : FiniteHopf A C) (hB : B ⊆ C) (hx : x ∈ C)
    (h : Cyclic A B C x l) {f : Form p} (hf : Closed A C s f) (t : ℤ) :
    Connect (cyclicExtension Q h).first (s+1) t (projected T (s+1) t (δ A (pre D.G f)))
      (projected T (s+2) (t+Periodic.shift x 1) (pre (eps p) (pair D.H f))) := by
  refine ⟨projected T (s+1) (t+Periodic.shift x 1) (pair D.H f),proj_kill T
    (pull_kill T hc hB ?_),?_,?_⟩
  · rintro i hi hp j (_ | ⟨k,w⟩) _ hw _
    · simp at hw
    have hz : D.H (A.mul (basis p i) (basis p j)) = 0 :=
      D.Hker (Submodule.subset_span ⟨i,hi,hp,_,rfl⟩)
    rw [entry_pair,hz,LinearMap.zero_apply,zero_mul]
  · have he : Agree C (s+2) (δ A (pre D.G f)) (left A x (pair D.H f)) := by
      intro w hw hm
      match w with
      | i::j::w =>
        have hj := hf (j::w) (by simp at hw; simp [hw]) (fun a ha => hm a (by simp [ha]))
        rw [pre] at hj
        rw [δ_pre,hj,left,entry_pair,show A.mul (basis p x) = Selected.L A x by rfl,D.lower]
        ring
      | [] | [_] => simp at hw
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply,(canonical_ops Q h).1,projected,projected,
      LinearMap.comp_apply,LinearMap.comp_apply,part_op,pull_congr T he,
      pull_left T hc hx,op,pow_one]
  · rw [← proj_delta T hc]
    exact (proj_congr T (D.closed h hf)).symm

def repeatPair (H : Pairing p) : ℕ → Form p → Form p
  | 0, f => f
  | n+1, f => repeatPair H n (pair H f)

def IsBoundary (A : Steenrod p) (C : Set (Op p)) (n : ℕ) (f : Form p) :=
  0 < n ∧ ∃ g : Form p, Agree C (n+1) (δ A (pre (eps p) g)) (pre (eps p) f)

theorem from_boundary (hc : FiniteHopf A C) {f : Form p} (hf : IsBoundary A C s f) :
    Exact (red Q C) t s (projected T s t (pre (eps p) f)) := by
  cases s with
  | zero => exact (Nat.lt_irrefl _ hf.1).elim
  | succ s =>
    obtain ⟨_,g,hg⟩ := hf
    refine ⟨projected T s t (pre (eps p) g),proj_kill T (pull_kill T hc (Set.Subset.rfl) ?_),?_⟩
    · intro i _ hp j w _ _ _
      rw [entry_pre,eps_mul,eps_zero hp,zero_mul,zero_mul]
    · rw [← proj_delta T hc,proj_congr T hg]

theorem pull_periods (hc : FiniteHopf A C) (hB : B ⊆ C) (hx : x ∈ C)
    (h : Cyclic A B C x l) {f : Form p} (hf : Closed A C s f)
    (hb : IsBoundary A C (s+2*n) (repeatPair D.H n f)) (t : ℤ) :
    Iterate (cyclicExtension Q h) n s t (projected T s t (pre (eps p) f)) := by
  induction n generalizing s f t with
  | zero =>
    simp only [repeatPair,mul_zero,add_zero] at hb
    exact from_boundary T hc hb
  | succ n ih =>
    rw [repeatPair,show s+2*(n+1) = s+2+2*n by omega] at hb
    exact ⟨_,_,first_lift T D hc hB hx h f s t,
      second_lift T D hc hB hx h hf _,ih (D.closed h hf) hb _⟩

def emptyForm (p : ℕ) : Form p := fun _ => 1

theorem empty_closed (A : Steenrod p) (C : Set (Op p)) : Closed A C 0 (emptyForm p) := by
  rintro (_ | ⟨i,(_ | ⟨j,w⟩)⟩) hw _
  · simp at hw
  · rw [δ,pre]
  · simp at hw

theorem pull_empty : projected T 0 0 (pre (eps p) (emptyForm p)) = aug Q := by
  have hz : pull T 0 (pre (eps p) (emptyForm p)) = aug Q := by
    apply (T 0).uniq
    intro i hi j
    rw [pull_zero T _ hi,pre,emptyForm,mul_one]
    unfold aug
    rw [LinearMap.comp_apply,LinearMap.comp_apply,Q.aug.equivariant]
    change _ = (scalarEquiv A) (eps p (basis p i) • Q.aug.f _)
    rw [map_smul]; rfl
  rw [projected,hz]
  exact LinearMap.ext fun v => Relative.eval_part (cocycle_iff.mp (scalar_cycle Q C)).1 v

/-- The remaining calculation is an identity of functions on lists
of Milnor operations. No resolutions occur in the statement. -/
def CarryNilpotent : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {A : Steenrod p} {C : Set (Op p)} {x : Op p} {u k : ℕ},
    FiniteHopf A C → Selected A C x p → 0 < u → u ≤ k →
    x.2.val = (List.replicate (p^k) u,[]) →
    ∃ (D : Carry A (Exterior.rest C x) x (p-1)) (n : ℕ),
      IsBoundary A C (2*n) (repeatPair D.H n (emptyForm p))

theorem to_unit (hn : CarryNilpotent) : UnitNilpotence := by
  intro p inst A C x u k hc hs hu hk hx h
  obtain ⟨D,n,hb⟩ := hn hc hs hu hk hx
  have hfin : Finite (scalar A).I := inferInstanceAs (Finite Unit)
  obtain ⟨Q⟩ := resolutions p Fact.out A (scalar A) hfin
  let T : Frames Q C := fun s => (frame_exists hc (Q.P s)).some
  refine ⟨Q,n,?_⟩
  have he := pull_periods T D hc (fun _ hi => hi.1) hs.1 h (empty_closed A C)
    (n := n) (by simpa using hb) 0
  rw [pull_empty] at he
  exact he

theorem bar_reduction (hn : CarryNilpotent) : MargolisNilpotenceSpec.result :=
  reduction (to_unit hn)

theorem replace_pair {H J : Pairing p}
    (hj : ∀ i ∈ C, ∀ a, H (basis p i) a = J (basis p i) a)
    {f g : Form p} (h : Agree C s f g) (n : ℕ) :
    Agree C (s+2*n) (repeatPair H n f) (repeatPair J n g) := by
  induction n generalizing s f g with
  | zero => simpa [repeatPair] using h
  | succ n ih =>
    rw [show s+2*(n+1) = s+2+2*n by omega,repeatPair,repeatPair]
    apply ih
    intro w hw hm
    match w with
    | [] | [_] => simp at hw
    | i::j::w =>
      rw [pair,pair,hj i (hm i (by simp)),h w (by simpa using hw) (fun a ha => hm a (by simp [ha]))]

end Bar

namespace Binary

/-- The characteristic-two calculation only uses derivations. The
commutator of the differential with the letterwise action of a
primitive is the inner derivation by that primitive. -/
structure Der (S : Type*) [Ring S] extends S →+ S where
  prod : ∀ a b, toAddMonoidHom (a*b) = toAddMonoidHom a * b + a * toAddMonoidHom b

variable {S : Type*} [Ring S]

instance : CoeFun (Der S) (fun _ => S → S) := ⟨fun d => d.toAddMonoidHom⟩

theorem Der.add (D : Der S) (a b : S) : D (a+b) = D a + D b := map_add D.toAddMonoidHom _ _

structure Calculus (S : Type*) [Ring S] where
  d : Der S
  R : ℕ → Der S
  X : ℕ → S
  good : S → Prop
  add : ∀ {a b}, good a → good b → good (a+b)
  mul : ∀ {a b}, good a → good b → good (a*b)
  one : good 1
  zero : good 0
  letters : ∀ i, good (X i)
  stable : ∀ i {a}, good a → good (R i a)
  twice : ∀ a : S, a+a = 0
  closed : ∀ i, d (X i) = 0
  flip : ∀ i j, R i (X j) = R j (X i)
  square : ∀ i, R i (X i) = X (i+1)
  comm : ∀ i {a}, good a → d (R i a) = X i*a + a*X i + R i (d a)

namespace Calculus
variable (E : Calculus S)

theorem good_pow (k n : ℕ) : E.good (E.X k ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact E.one
  | succ n ih => rw [pow_succ]; exact E.mul ih (E.letters k)

theorem Der_pow (D : Der S) {x : S} (hx : D x = 0) (n : ℕ) : D (x^n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero]
    have h := D.prod 1 1
    simp only [one_mul,mul_one] at h
    exact add_left_cancel (a := D 1) (by rw [add_zero]; exact h.symm)
  | succ n ih =>
    rw [pow_succ,D.prod,ih,hx,zero_mul,mul_zero,add_zero]

/-- If dg = a*y with a a power of x, commute g past successive
copies of x. Each commutation contributes a correction a*R_y(x). -/
theorem telescope {k j n : ℕ} {g : S} (hg : E.good g)
    (hd : E.d g = E.X k ^ n * E.X j) (ht : E.X (k+1) = 0) (m : ℕ) :
    ∃ w, E.good w ∧ E.d w = E.X k ^ m * g + g * E.X k ^ m +
      E.X k ^ n * E.R j (E.X k ^ m) := by
  have hx : E.R k (E.X k ^ n) = 0 := Der_pow _ ((E.square k).trans ht) n
  have he := E.comm k hg
  rw [hd,(E.R k).prod,hx,zero_mul,zero_add,E.flip k j] at he
  induction m with
  | zero =>
    refine ⟨0,E.zero,?_⟩
    have ho : E.R j ((1 : S)^0) = 0 := Der_pow _ (x := 1)
      (by
        have h := (E.R j).prod 1 1
        simp only [one_mul,mul_one] at h
        exact add_left_cancel (a := E.R j 1) (by rw [add_zero]; exact h.symm)) 0
    rw [pow_zero] at ho
    rw [pow_zero,ho,mul_zero,add_zero,one_mul,mul_one,E.twice]
    exact map_zero E.d.toAddMonoidHom
  | succ m ih =>
    obtain ⟨w,hw,ew⟩ := ih
    refine ⟨w * E.X k + E.X k ^ m * E.R k g,
      E.add (E.mul hw (E.letters _)) (E.mul (E.good_pow _ _) (E.stable _ hg)),?_⟩
    rw [E.d.add,E.d.prod,E.d.prod,ew,E.closed,Der_pow _ (E.closed _) m,
      mul_zero,zero_mul,add_zero,zero_add,he,pow_succ,(E.R j).prod]
    simp only [add_mul,mul_add,← mul_assoc]
    rw [show E.X k ^ m * E.X k ^ n = E.X k ^ n * E.X k ^ m by
      rw [← pow_add,Nat.add_comm,pow_add]]
    have z := E.twice (E.X k ^ m * g * E.X k)
    have cancel (a b c : S) (h : a = b+(c+c)) : a = b := by rw [h,E.twice,add_zero]
    apply cancel _ _ (E.X k ^ m * g * E.X k)
    abel

theorem double {k j n : ℕ} {g : S} (hg : E.good g)
    (hd : E.d g = E.X k ^ n * E.X j) (ht : E.X (k+1) = 0) :
    ∃ w, E.good w ∧ E.d w = E.X k ^ (n+n) * E.X (j+1) := by
  obtain ⟨w,hw,ew⟩ := E.telescope hg hd ht n
  let a := E.X k ^ n
  refine ⟨a * E.R j g + g*g + w*E.X j,
    E.add (E.add (E.mul (E.good_pow _ _) (E.stable j hg)) (E.mul hg hg))
      (E.mul hw (E.letters _)),?_⟩
  have ha : E.d a = 0 := Der_pow _ (E.closed k) n
  rw [E.d.add,E.d.add,E.d.prod,E.d.prod,E.d.prod,ha,E.comm j hg,ew,hd,
    (E.R j).prod,E.square,E.closed,zero_mul,zero_add,mul_zero,add_zero,pow_add]
  change a * (E.X j * g + g * E.X j + (E.R j a * E.X j + a * E.X (j+1))) +
    (a * E.X j * g + g * (a * E.X j)) +
    (a * g + g * a + a * E.R j a) * E.X j = a * a * E.X (j+1)
  simp only [add_mul,mul_add,← mul_assoc]
  let z := a * E.X j * g + a * g * E.X j + a * E.R j a * E.X j + g * a * E.X j
  calc
    _ = a * a * E.X (j+1) + (z+z) := by unfold z; abel
    _ = _ := by rw [E.twice,add_zero]

theorem nil {k j : ℕ} (hj : j ≤ k) (ht : E.X (k+1) = 0) {g : S}
    (hg : E.good g) (hd : E.d g = E.X k * E.X j) :
    ∃ w, E.good w ∧ E.d w = E.X k ^ (2^(k-j)+1) := by
  have step (i : ℕ) : ∃ w, E.good w ∧ E.d w = E.X k ^ (2^i) * E.X (j+i) := by
    induction i with
    | zero => exact ⟨g,hg,by simpa using hd⟩
    | succ i ih =>
      obtain ⟨w,hw,he⟩ := ih
      rw [pow_succ,mul_two,← Nat.add_assoc]
      exact E.double hw he ht
  simpa [Nat.add_sub_of_le hj,← pow_succ] using step (k-j)
end Calculus

open Bar Resolution
set_option maxHeartbeats 900000
variable {C : Set (Op 2)} {A : Steenrod 2}

abbrev K := ZMod 2
abbrev F := Form 2

def vanish (C : Set (Op 2)) : Submodule K F where
  carrier := {f | ∀ w, (∀ i ∈ w, i ∈ C) → f w = 0}
  zero_mem' := by intro w _; rfl
  add_mem' := by intro f g hf hg w hw; rw [Pi.add_apply,hf w hw,hg w hw,add_zero]
  smul_mem' := by intro a f hf w hw; rw [Pi.smul_apply,hf w hw,smul_zero]

abbrev Vq (C : Set (Op 2)) := F ⧸ vanish C
abbrev E (C : Set (Op 2)) := Module.End K (Vq C)
abbrev q (C : Set (Op 2)) := (vanish C).mkQ

theorem q_eq {f g : F} : q C f = q C g ↔ ∀ w, (∀ i ∈ w, i ∈ C) → f w = g w := by
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  change (∀ w, (∀ i ∈ w, i ∈ C) → (f-g) w = 0) ↔ _
  simp only [Pi.sub_apply,sub_eq_zero]

theorem twiceK (a : K) : a+a = 0 := by
  rw [← two_mul,show (2 : K) = 0 by decide,zero_mul]

theorem twiceE (a : E C) : a+a = 0 := by
  rw [← two_smul K,show (2 : K) = 0 by decide,zero_smul]

theorem extq {a b : E C} (h : ∀ f, a (q C f) = b (q C f)) : a = b := by
  apply LinearMap.ext
  intro v
  obtain ⟨f,rfl⟩ := (vanish C).mkQ_surjective v
  exact h f

theorem extword {a b : E C}
    (h : ∀ f, ∃ g k, a (q C f) = q C g ∧ b (q C f) = q C k ∧
      ∀ w, (∀ i ∈ w, i ∈ C) → g w = k w) : a = b := by
  apply extq
  intro f
  obtain ⟨g,k,hg,hk,he⟩ := h f
  rw [hg,hk]
  exact q_eq.mpr he

theorem entry_zero {f : F} {w : List (Op 2)} (hw : ∀ i ∈ w, i ∈ C)
    (hf : f ∈ vanish C) {z : Alg 2} (hz : z ∈ Selected.space C) : entry f w z = 0 := by
  apply Cartan.agree (entry f w) 0 z
  intro i hi
  rw [entry,lin_basis]
  exact hf (i::w) (by simp [hz i hi]; exact hw)

theorem cut_zero {i : Op 2} (hi : i ∈ C) {f : F} (hf : f ∈ vanish C) :
    cut i f ∈ vanish C := by
  intro w hw
  exact hf (i::w) (by simp [hi]; exact hw)

def front (C : Set (Op 2)) (G : Func 2) : E C :=
  (vanish C).mapQ (vanish C) (show F →ₗ[K] F from {
    toFun := pre G
    map_add' := by intro f g; funext w; cases w <;> simp [pre,mul_add]
    map_smul' := by intro a f; funext w; cases w <;> simp [pre]; ring }) (by
      intro f hf w hw
      change pre G f w = 0
      cases w with
      | nil => rfl
      | cons i w => rw [pre,hf w (fun j hj => hw j (by simp [hj])),mul_zero])

theorem front_q (G : Func 2) (f : F) : front C G (q C f) = q C (pre G f) := rfl

def tailD (hc : FiniteHopf A C) : E C :=
  (vanish C).mapQ (vanish C) (show F →ₗ[K] F from {
    toFun := δ A
    map_add' := fun f g => funext (delta_add A f g)
    map_smul' := fun a f => funext (δ_smul a f) }) (by
      intro f hf w hw
      change δ A f w = 0
      induction w generalizing f with
      | nil => rfl
      | cons i w ih =>
        have hi := hw i (by simp)
        cases w with
        | nil => rw [δ,hf [] (by simp),mul_zero]
        | cons j w =>
          have hj := hw j (by simp)
          rw [δ,entry_zero (C := C) (fun a ha => hw a (by simp [ha])) hf
            (hc.2.2.1 i hi j hj),ih (cut_zero hi hf) (fun a ha => hw a (by simp [ha])),sub_zero])

def diff (hc : FiniteHopf A C) := tailD hc + front C (eps 2)

theorem diff_q (hc : FiniteHopf A C) (f : F) :
    diff hc (q C f) = q C (δ A f + pre (eps 2) f) := by rw [map_add]; rfl

def slots (D : Module.End K (Alg 2)) (f : F) : F
  | [] => 0
  | i::w => entry f w (D (basis 2 i)) + slots D (cut i f) w

structure Action (C : Set (Op 2)) where
  D : Module.End K (Alg 2)
  mem : ∀ i ∈ C, D (basis 2 i) ∈ Selected.space C

def act (d : Action C) : E C :=
  (vanish C).mapQ (vanish C) (show F →ₗ[K] F from {
    toFun := slots d.D
    map_add' := by
      intro f g
      funext w
      induction w generalizing f g with
      | nil => simp [slots]
      | cons i w ih =>
        rw [Pi.add_apply,slots,slots,slots,entry_add,map_add,ih,Pi.add_apply]
        abel
    map_smul' := by
      intro a f
      funext w
      induction w generalizing f with
      | nil => simp [slots]
      | cons i w ih =>
        rw [slots,map_smul,ih,entry_smul]; simp only [Pi.smul_apply,slots,RingHom.id_apply,smul_eq_mul,mul_add] }) (by
      intro f hf w hw
      change slots d.D f w = 0
      induction w generalizing f with
      | nil => rfl
      | cons i w ih =>
        have hi := hw i (by simp)
        have hm : ∀ j ∈ w, j ∈ C := fun j hj => hw j (by simp [hj])
        rw [slots,entry_zero hm hf (d.mem i hi),ih (cut_zero hi hf) hm,add_zero])

theorem act_q (d : Action C) (f : F) : act d (q C f) = q C (slots d.D f) := rfl

def ad (a : E C) : Der (E C) where
  toFun b := a * b + b * a
  map_zero' := by simp
  map_add' := by intro b c; rw [mul_add,add_mul]; abel
  prod b c := by
    change a*(b*c)+(b*c)*a = (a*b+b*a)*c+b*(a*c+c*a)
    simp only [add_mul,mul_add,mul_assoc]
    rw [add_assoc,← add_assoc (b * (a*c)),twiceE,zero_add]

theorem ad_apply (a b : E C) : ad a b = a*b + b*a := rfl

theorem ad_one (a : E C) : ad a 1 = 0 := by rw [ad_apply,mul_one,one_mul,twiceE]

theorem slot_smul (D : Module.End K (Alg 2)) (a : K) (f : F) (w : List (Op 2)) :
    slots D (a • f) w = a * slots D f w := by
  induction w generalizing f with
  | nil => simp [slots]
  | cons i w ih => rw [slots,map_smul,ih,entry_smul,slots,mul_add]

theorem slot_pre (D : Module.End K (Alg 2)) (G : Func 2) (f : F) (i : Op 2)
    (w : List (Op 2)) :
    slots D (pre G f) (i::w) = G (D (basis 2 i)) * f w + G (basis 2 i) * slots D f w := by
  rw [slots,entry_pre,show cut i (pre G f) = G (basis 2 i) • f from rfl,slot_smul]

theorem act_front (d : Action C) (G : Func 2) :
    ad (act d) (front C G) = front C (G.comp d.D) := by
  apply extq
  intro f
  rw [ad_apply,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,front_q,act_q,
    act_q,front_q,front_q,← map_add]
  apply q_eq.mpr
  intro w _
  cases w with
  | nil => simp [pre,slots]
  | cons i w => rw [Pi.add_apply,slot_pre,pre,pre,LinearMap.comp_apply,add_assoc,twiceK,add_zero]

def cop (A : Steenrod 2) (G : Func 2) : Pairing 2 where
  toFun z := G.comp (A.mul z) + eps 2 z • G + G z • eps 2
  map_add' := by intro a b; apply LinearMap.ext; intro c; simp [add_mul]; ring
  map_smul' := by intro a b; apply LinearMap.ext; intro c; simp [mul_assoc]

theorem cop_apply (A : Steenrod 2) (G : Func 2) (a b : Alg 2) :
    cop A G a b = G (A.mul a b) + eps 2 a * G b + G a * eps 2 b := rfl

theorem subK (a b : K) : a - b = a+b := by
  rw [sub_eq_add_neg,show -b = b from neg_eq_of_add_eq_zero_left (twiceK b)]

theorem diff_front (hc : FiniteHopf A C) (G : Func 2) (f : F) :
    ad (diff hc) (front C G) (q C f) = q C (Bar.pair (cop A G) f) := by
  rw [ad_apply,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,front_q,diff_q,
    diff_q,front_q,← map_add]
  apply q_eq.mpr
  intro w _
  match w with
  | [] | [_] => simp [pre,δ,Bar.pair]
  | i::j::w =>
    simp only [Pi.add_apply,δ_pre,pre,Bar.pair,cop_apply,subK,add_mul,mul_add,mul_assoc]
    have cancel (a b c : K) (h : a = b+(c+c)) : a = b := by rw [h,twiceK,add_zero]
    apply cancel _ _ (G (basis 2 i) * δ A f (j::w))
    abel

theorem slot_pair (D : Module.End K (Alg 2)) (H : Pairing 2) (f : F) (i j : Op 2)
    (w : List (Op 2)) :
    slots D (Bar.pair H f) (i::j::w) = H (D (basis 2 i)) (basis 2 j) * f w +
      (H (basis 2 i) (D (basis 2 j)) * f w + H (basis 2 i) (basis 2 j) * slots D f w) := by
  rw [slots,entry_pair,show cut i (Bar.pair H f) = pre (H (basis 2 i)) f by
    funext z; cases z <;> rfl,slot_pre]

def Leibniz (A : Steenrod 2) (d : Action C) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, d.D (A.mul (basis 2 i) (basis 2 j)) =
    A.mul (d.D (basis 2 i)) (basis 2 j) + A.mul (basis 2 i) (d.D (basis 2 j))

theorem cancelK (a b z : K) (h : a+(z+z) = b) : a=b := by rwa [twiceK,add_zero] at h

theorem front_comm (hc : FiniteHopf A C) (d : Action C) (hd : Leibniz A d) (G : Func 2) :
    ad (diff hc) (ad (act d) (front C G)) =
      ad (front C ((eps 2).comp d.D)) (front C G) + ad (act d) (ad (diff hc) (front C G)) := by
  apply extq
  intro f
  rw [act_front,diff_front,LinearMap.add_apply,ad_apply,ad_apply,
    LinearMap.add_apply,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,
    Module.End.mul_apply,Module.End.mul_apply,front_q,front_q,front_q,front_q,
    diff_front,act_q,act_q,diff_front,← map_add,← map_add,← map_add]
  apply q_eq.mpr
  intro w hm
  match w with
  | [] => simp [pre,Bar.pair,slots]
  | [i] =>
    have hz : entry (Bar.pair (cop A G) f) [] (d.D (basis 2 i)) = 0 := by
      apply on_basis (f := entry (Bar.pair (cop A G) f) []) (g := 0) _ (d.D (basis 2 i))
      intro a
      rw [entry,lin_basis]; rfl
    simp [slots,hz,pre,Bar.pair]
  | i::j::w =>
    simp only [Pi.add_apply,slot_pair,pre,Bar.pair,cop_apply,LinearMap.comp_apply,
      hd i (hm i (by simp)) j (hm j (by simp)),map_add]
    let a := basis 2 i
    let b := basis 2 j
    apply cancelK _ _ (eps 2 (d.D a)*G b*f w + G a*eps 2 (d.D b)*f w +
      cop A G a b * slots d.D f w)
    unfold a b
    rw [cop_apply]
    ring

inductive Good (C : Set (Op 2)) : E C → Prop
  | zero : Good C 0
  | one : Good C 1
  | letter (G : Func 2) : Good C (front C G)
  | add {a b} : Good C a → Good C b → Good C (a+b)
  | mul {a b} : Good C a → Good C b → Good C (a*b)

theorem Good.stable (d : Action C) {a : E C} (ha : Good C a) : Good C (ad (act d) a) := by
  induction ha with
  | zero => rw [ad_apply,mul_zero,zero_mul,add_zero]; exact .zero
  | one => rw [ad_one]; exact .zero
  | letter G => rw [act_front]; exact .letter _
  | add _ _ h k => rw [Der.add]; exact .add h k
  | mul ha hb h k => rw [Der.prod]; exact .add (.mul h hb) (.mul ha k)

theorem Good.comm (hc : FiniteHopf A C) (d : Action C) (hd : Leibniz A d)
    {a : E C} (ha : Good C a) :
    ad (diff hc) (ad (act d) a) =
      ad (front C ((eps 2).comp d.D)) a + ad (act d) (ad (diff hc) a) := by
  induction ha with
  | zero => simp only [ad_apply,mul_zero,zero_mul,add_zero]
  | one => simp only [ad_one]; simp only [ad_apply,mul_zero,zero_mul,add_zero]
  | letter G => exact front_comm hc d hd G
  | add _ _ h k =>
    simp only [Der.add,h,k]
    abel
  | mul _ _ h k =>
    simp only [Der.prod,Der.add,h,k,add_mul,mul_add]
    abel

theorem front_eq {G H : Func 2} (he : ∀ i ∈ C, G (basis 2 i) = H (basis 2 i)) :
    front C G = front C H := by
  apply extq
  intro f
  rw [front_q,front_q]
  apply q_eq.mpr
  rintro (_ | ⟨i,w⟩) hm
  · rfl
  · rw [pre,pre,he i (hm i (by simp))]

theorem front_zero {G : Func 2} (he : ∀ i ∈ C, G (basis 2 i) = 0) : front C G = 0 := by
  apply extq
  intro f
  rw [front_q,LinearMap.zero_apply,← map_zero (q C)]
  apply q_eq.mpr
  rintro (_ | ⟨i,w⟩) hm
  · rfl
  · rw [pre,he i (hm i (by simp)),zero_mul]; rfl

theorem diff_zero (hc : FiniteHopf A C) {G : Func 2}
    (h : ∀ i ∈ C, ∀ j ∈ C, cop A G (basis 2 i) (basis 2 j) = 0) :
    ad (diff hc) (front C G) = 0 := by
  apply extq
  intro f
  rw [diff_front,LinearMap.zero_apply,← map_zero (q C)]
  apply q_eq.mpr
  intro w hm
  match w with
  | [] | [_] => rfl
  | i::j::w => rw [Bar.pair,h i (hm i (by simp)) j (hm j (by simp)),zero_mul]; rfl

theorem diff_mul (hc : FiniteHopf A C) {G H J : Func 2}
    (h : ∀ i ∈ C, ∀ j ∈ C, cop A G (basis 2 i) (basis 2 j) = H (basis 2 i)*J (basis 2 j)) :
    ad (diff hc) (front C G) = front C H * front C J := by
  apply extq
  intro f
  rw [diff_front,Module.End.mul_apply,front_q,front_q]
  apply q_eq.mpr
  intro w hm
  match w with
  | [] | [_] => simp [Bar.pair,pre]
  | i::j::w => rw [Bar.pair,h i (hm i (by simp)) j (hm j (by simp)),pre,pre,mul_assoc]

open Restriction MilnorConvolution
def atOp (i : Op 2) : Func 2 := Finsupp.lapply i

def slice (x : Op 2) : Square 2 →ₗ[K] Alg 2 :=
  Finsupp.lcomapDomain (Prod.mk x) (fun _ _ e => congrArg Prod.snd e)

theorem slice_basis (x i j : Op 2) :
    slice x (basis 2 (i,j)) = basis 2 i x • basis 2 j := by
  ext k
  change basis 2 (i,j) (x,k) = _
  rw [Finsupp.smul_apply]
  simp [basis,Finsupp.single_apply,ite_and]
  split_ifs <;> rfl

theorem slice_tensor (x : Op 2) (u v : Alg 2) :
    slice x (tensor u v) = u x • v := by
  ext k
  exact tensor_apply u v x k

def contraction (hc : FiniteHopf A C) (x : Op 2) : Action C where
  D := Selected.D A x
  mem _ hi := Selected.D_mem hc x (Selected.basic hi)

theorem contraction_eps (hc : FiniteHopf A C) (x : Op 2) :
    (eps 2).comp (contraction hc x).D = atOp x := by
  apply LinearMap.ext
  exact fun a => (counit A x a).1

theorem contraction_leibniz (hc : FiniteHopf A C) (x : Op 2)
    (hp : ∀ i ∈ C, ∀ j ∈ C, A.mul (basis 2 i) (basis 2 j) x =
      basis 2 i x * eps 2 (basis 2 j) + eps 2 (basis 2 i) * basis 2 j x) :
    Leibniz A (contraction hc x) := by
  intro i hi j hj
  let e := oneOp 2
  let a := diag A (basis 2 i)
  let b := diag A (basis 2 j)
  have ea : slice e a = basis 2 i := by ext k; exact (counit A k _).2
  have eb : slice e b = basis 2 j := by ext k; exact (counit A k _).2
  change slice x (diag A (A.mul (basis 2 i) (basis 2 j))) =
    A.mul (slice x a) (basis 2 j) + A.mul (basis 2 i) (slice x b)
  rw [diag_mul]
  suffices slice x (box A a b) = A.mul (slice x a) (slice e b) +
      A.mul (slice e a) (slice x b) by rwa [ea,eb] at this
  apply Cartan.agree ((slice x).comp ((box A).flip b))
    (((A.mul.flip (slice e b)).comp (slice x)) + ((A.mul.flip (slice x b)).comp (slice e))) a
  rintro ⟨u,v⟩ hu
  have hu' := Profile.support_left A i (u,v) hu
  have hmu : u ∈ C := hc.2.2.2 i hi _ hu'.1 hu'.2
  let r := basis 2 (u,v)
  apply Cartan.agree ((slice x).comp (box A r))
    (((A.mul (slice x r)).comp (slice e)) + ((A.mul (slice e r)).comp (slice x))) b
  rintro ⟨w,z⟩ hw
  have hw' := Profile.support_left A j (w,z) hw
  have hmw : w ∈ C := hc.2.2.2 j hj _ hw'.1 hw'.2
  have neg : (-1:ZMod 2) = 1 := by decide
  simp only [LinearMap.comp_apply,LinearMap.add_apply,r,box,lin_basis,cross,neg,one_pow,
    one_smul,slice_tensor,hp u hmu w hmw,slice_basis,map_smul,LinearMap.smul_apply,
    smul_smul,add_smul,eps,Finsupp.lapply_apply,e]
  rw [mul_comm (basis 2 w (oneOp 2)),mul_comm (basis 2 w x)]

variable {x : Op 2} {u k : ℕ}

theorem idx_ne (hu : 0 < u) (j : ℕ) : idx 2 u j ≠ oneOp 2 := by
  intro he
  have hm : u ∈ (idx 2 u j).2.val.1 := by rw [idx_val 2 j hu]; simp
  rw [he] at hm
  exact List.not_mem_nil hm

theorem coord_cop (z : Op 2) (hz : z ≠ oneOp 2) (f : Op 2 → Op 2 → K)
    (hf : ∀ i, f (oneOp 2) i = 0 ∧ f i (oneOp 2) = 0)
    (h : ∀ i ∈ C, ∀ j ∈ C, i ≠ oneOp 2 → j ≠ oneOp 2 →
      A.mul (basis 2 i) (basis 2 j) z = f i j)
    (i : Op 2) (hi : i ∈ C) (j : Op 2) (hj : j ∈ C) :
    cop A (atOp z) (basis 2 i) (basis 2 j) = f i j := by
  rw [cop_apply]
  by_cases ei : i = oneOp 2
  · subst i
    rw [(A.unit _).1,(hf j).1]
    simp [atOp,eps,basis,hz,twiceK]
  by_cases ej : j = oneOp 2
  · subst j
    rw [(A.unit _).2,(hf i).2]
    simp [atOp,eps,basis,hz,twiceK]
  rw [eps_zero (Nat.pos_of_ne_zero fun e => ei (op_zero Nat.prime_two i e)),
    eps_zero (Nat.pos_of_ne_zero fun e => ej (op_zero Nat.prime_two j e)),
    zero_mul,mul_zero,add_zero,add_zero]
  exact h i hi j hj ei ej

theorem idx_cop (hs : Selected A C x 2)
    (hx : x.2.val = (List.replicate (2^k) u,[])) (hu : 0 < u) (m : ℕ)
    (i : Op 2) (hi : i ∈ C) (j : Op 2) (hj : j ∈ C) :
    cop A (atOp (idx 2 u m)) (basis 2 i) (basis 2 j) = 0 :=
  coord_cop _ (idx_ne hu m) (fun _ _ => 0) (fun _ => ⟨rfl,rfl⟩)
    (fun _ hi _ hj ni nj => primitive hs hx hu hi hj ni nj m) i hi j hj

theorem idx_leibniz (hc : FiniteHopf A C) (hs : Selected A C x 2)
    (hx : x.2.val = (List.replicate (2^k) u,[])) (hu : 0 < u) (m : ℕ) :
    Leibniz A (contraction hc (idx 2 u m)) := by
  apply contraction_leibniz
  intro i hi j hj
  have h := idx_cop hs hx hu m i hi j hj
  rw [cop_apply,add_assoc] at h
  have eq := eq_neg_of_add_eq_zero_left h
  rw [show ∀ a : K, -a = a from fun a => neg_eq_of_add_eq_zero_left (twiceK a),add_comm] at eq
  exact eq

theorem ev_idx (hu : 0 < u) (j : ℕ) :
    ev (idx 2 u j) = prod 2 (X 2) (List.replicate (2^j) u) := by
  unfold ev test
  rw [idx_val 2 j hu]
  exact right_unit _ (fun _ => cleanX Nat.prime_two _)

theorem idx_product (hu : 0 < u) (m n : ℕ) :
    Cartan.C 2 (ev (idx 2 u m)) (ev (idx 2 u n)) =
      prod 2 (X 2) (List.replicate (2^m + 2^n) u) := by
  rw [ev_idx hu,ev_idx hu,cat_prod _ _ _ (fun _ j _ => cleanDelta (noZero Nat.prime_two j)),
    List.replicate_add]

theorem idx_flip (hc : FiniteHopf A C) (hu : 0 < u) (i j : ℕ) :
    (atOp (idx 2 u j)).comp (contraction hc (idx 2 u i)).D =
      (atOp (idx 2 u i)).comp (contraction hc (idx 2 u j)).D := by
  apply LinearMap.ext
  intro v
  change diag A v (idx 2 u i,idx 2 u j) = diag A v (idx 2 u j,idx 2 u i)
  apply by_words A ((Finsupp.lapply _).comp (diag A)) ((Finsupp.lapply _).comp (diag A)) _ v
  intro w hw
  have he (a b : ℕ) : diag A (A.word w) (idx 2 u a,idx 2 u b) =
      prod 2 (X 2) (List.replicate (2^a + 2^b) u) w := by
    exact ((total_coord A _).choose_spec _).trans (((coord_exists A _ _).choose_spec.1 w hw).trans
      (congrFun (idx_product hu a b) w))
  change diag A (A.word w) (idx 2 u i,idx 2 u j) = diag A (A.word w) (idx 2 u j,idx 2 u i)
  rw [he,he,Nat.add_comm (2^i)]

theorem idx_square (hc : FiniteHopf A C) (hu : 0 < u) (i : ℕ) :
    (atOp (idx 2 u i)).comp (contraction hc (idx 2 u i)).D = atOp (idx 2 u (i+1)) := by
  apply LinearMap.ext
  intro v
  have e : ev (idx 2 u (i+1)) = (1:K) • Cartan.C 2 (ev (idx 2 u i)) (ev (idx 2 u i)) := by
    rw [one_smul,idx_product hu,ev_idx hu,pow_succ,mul_two]
  have h := Profile.factor_coord A e v
  rw [one_mul] at h
  exact h.symm

def calculus (hc : FiniteHopf A C) (hs : Selected A C x 2)
    (hx : x.2.val = (List.replicate (2^k) u,[])) (hu : 0 < u) : Calculus (E C) where
  d := ad (diff hc)
  R m := ad (act (contraction hc (idx 2 u m)))
  X m := front C (atOp (idx 2 u m))
  good := Good C
  add := Good.add
  mul := Good.mul
  one := .one
  zero := .zero
  letters _ := .letter _
  stable _ _ h := h.stable _
  twice := twiceE
  closed m := diff_zero hc (idx_cop hs hx hu m)
  flip i j := by rw [act_front,act_front,idx_flip hc hu i j]
  square i := by rw [act_front,idx_square hc hu i]
  comm i _ h := by
    rw [Good.comm hc _ (idx_leibniz hc hs hx hu i) h,contraction_eps,ad_apply]

theorem initial (hc : FiniteHopf A C) (hs : Selected A C x 2)
    (hx : x.2.val = (List.replicate (2^k) u,[])) (hu : 0 < u) (hk : u ≤ k) :
    ad (diff hc) (front C (atOp (idx 2 (u+u) (k-u)))) =
      front C (atOp x) * front C (atOp (idx 2 u (k-u))) := by
  have nx : x ≠ oneOp 2 := fun e => hs.pos.ne' (congrArg Sigma.fst e)
  apply diff_mul
  apply coord_cop _ (idx_ne (by omega) _) _
  · intro i
    simp [atOp,basis,nx,idx_ne hu]
  · intro i hi j hj ni nj
    exact reduced_coproduct hs hx hu hk hi hj ni nj

theorem nil_op (hc : FiniteHopf A C) (hs : Selected A C x 2)
    (hx : x.2.val = (List.replicate (2^k) u,[])) (hu : 0 < u) (hk : u ≤ k) :
    ∃ g : E C, ad (diff hc) g = front C (atOp x) ^ (2^u+1) := by
  let L := calculus hc hs hx hu
  have top : L.X (k+1) = 0 := by
    apply front_zero
    intro i hi
    have ne : idx 2 u (k+1) ≠ i := fun e => next_missing hs hx hu (e.symm ▸ hi)
    simp [atOp,basis,ne]
  have e : L.X k = front C (atOp x) := by
    change front C (atOp (idx 2 u k)) = _
    rw [Profile.op_ext _ x ((idx_val 2 k hu).trans hx.symm)]
  obtain ⟨g,_,he⟩ := L.nil (Nat.sub_le k u) top
    (g := front C (atOp (idx 2 (u+u) (k-u)))) (Good.letter _) (by
      rw [e]
      exact initial hc hs hx hu hk)
  rw [e,Nat.sub_sub_self hk] at he
  exact ⟨g,he⟩

def unitForm : F
  | [] => 1
  | _::_ => 0

theorem diff_unit (hc : FiniteHopf A C) : diff hc (q C unitForm) = 0 := by
  rw [diff_q,← map_zero (q C)]
  apply q_eq.mpr
  intro w _
  have hzero (z : List (Op 2)) : δ A 0 z = 0 := by
    simpa using δ_smul (A := A) 0 (0 : F) z
  match w with
  | [] => simp [δ,pre]
  | [i] => rw [Pi.add_apply,δ,pre,twiceK]; rfl
  | i::j::w =>
    have e : entry unitForm w = 0 := by
      apply LinearMap.ext
      apply on_basis
      intro a
      rw [entry,lin_basis]; rfl
    rw [Pi.add_apply,δ,e,show cut i unitForm = 0 by rfl,hzero,pre]
    simp [unitForm]

def simple (G : Func 2) : Pairing 2 := G.smulRight G

theorem pair_simple (G : Func 2) (f : F) :
    Bar.pair (simple G) f = pre G (pre G f) := by
  funext w
  match w with
  | [] | [_] => simp [Bar.pair,pre]
  | i::j::w => simp [Bar.pair,simple,pre,mul_assoc]

theorem repeat_q (G : Func 2) (n : ℕ) (f : F) :
    q C (repeatPair (simple G) n f) = (front C G ^ (2*n)) (q C f) := by
  induction n generalizing f with
  | zero => simp [repeatPair]
  | succ n ih =>
    rw [repeatPair,ih,pair_simple,Nat.mul_succ,pow_add,Module.End.mul_apply,
      sq,Module.End.mul_apply,front_q,front_q]

theorem to_boundary (hc : FiniteHopf A C) {G : Func 2} (hn : 0 < n) {g : E C}
    (hg : ad (diff hc) g = front C G ^ n) (hG : ad (diff hc) (front C G) = 0)
    {H : Pairing 2} (hH : ∀ i ∈ C, ∀ a, H (basis 2 i) a = simple G (basis 2 i) a) :
    IsBoundary A C (2*n) (repeatPair H n (emptyForm 2)) := by
  have h2 : ad (diff hc) (g * (front C G ^ n)) = front C G ^ (2*n) := by
    have hsq : ad (diff hc) (front C G ^ n) = 0 := Calculus.Der_pow _ hG n
    rw [Der.prod,hg,hsq,mul_zero,add_zero,two_mul,pow_add]
  obtain ⟨f,hf⟩ := (vanish C).mkQ_surjective ((g * (front C G ^ n)) (q C unitForm))
  have h := LinearMap.congr_fun h2 (q C unitForm)
  rw [ad_apply,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply (g * front C G ^ n) (diff hc),
    diff_unit,map_zero,add_zero,← repeat_q] at h
  change q C f = _ at hf
  rw [← hf,diff_q] at h
  have he := replace_pair (H := simple G) (J := H) (fun i hi a => (hH i hi a).symm) (s := 0) (C := C) (f := unitForm)
    (g := emptyForm 2) (by rintro (_ | ⟨i,w⟩) hw _; rfl; simp at hw) n
  rw [zero_add] at he
  refine ⟨by omega,f,?_⟩
  intro w hw hm
  match w with
  | [] => simp at hw
  | [_] => simp at hw; omega
  | i::j::w =>
    have hz : ∀ a ∈ j::w, a ∈ C := fun a ha => hm a (by simp [ha])
    have e := (q_eq.mp h (j::w) hz).trans (he (j::w) (by simpa using hw) hz)
    rw [Pi.add_apply,pre] at e
    rw [δ_pre,pre,eps_mul,← e,subK,mul_assoc,← mul_add,add_comm (eps 2 (basis 2 j)*f w)]


def binaryH (A : Steenrod 2) (x : Op 2) : Pairing 2 where
  toFun z := (atOp x).comp (A.mul (Selected.D A x z)) - atOp x (Selected.D A x z) • eps 2
  map_add' := by intro a b; apply LinearMap.ext; intro c; simp [add_mul]; ring
  map_smul' := by intro a b; apply LinearMap.ext; intro c; simp [mul_sub,mul_assoc]

theorem binaryH_apply (A : Steenrod 2) (x : Op 2) (z a : Alg 2) :
    binaryH A x z a = atOp x (A.mul (Selected.D A x z) a) -
      atOp x (Selected.D A x z) * eps 2 a := rfl

def carry (hc : FiniteHopf A C) (hs : Selected A C x 2) :
    Carry A (Exterior.rest C x) x (2-1) := by
  have hk : Selected.P A (Exterior.rest C x) ≤ ker (atOp x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,hp,v,rfl⟩
    have hi' : i ≠ oneOp 2 := fun e => hp.ne' (congrArg Sigma.fst e)
    have hn : x ≠ i := by
      intro e
      apply hi.2
      rw [e]
      exact ⟨.refl _,.refl _⟩
    change A.mul (basis 2 i) v x = 0
    rw [hs.primitive hi.1 hi']
    simp [basis,hn]
  have he (z : Alg 2) : atOp x (Selected.L A x z) = eps 2 z := by
    change A.mul (basis 2 x) z x = z (oneOp 2)
    rw [hs.primitive hs.1 (fun e => hs.pos.ne' (congrArg Sigma.fst e))]
    simp [basis]
  refine ⟨atOp x,binaryH A x,hk,?_,fun z => he z,?_,?_⟩
  · intro v hv
    have hm := hs.D_stable hc hv
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro a
    rw [binaryH_apply,show atOp x (A.mul _ a) = 0 from hk (right_pos hm a),
      show atOp x _ = 0 from hk hm,zero_mul,sub_zero]
    rfl
  · intro z a
    rw [binaryH_apply,hs.DX hc,map_add,LinearMap.add_apply,map_add (atOp x),
      map_smul,LinearMap.smul_apply,map_smul,map_add (atOp x),map_smul,
      show A.mul (Selected.L A x (Selected.D A x z)) a =
        Selected.L A x (A.mul (Selected.D A x z) a) from A.assoc _ _ _,he,he,eps_mul]
    simp only [smul_eq_mul]
    ring
  · apply LinearMap.ext
    intro a
    have he0 : Selected.D A x (basis 2 (oneOp 2)) = 0 :=
      Selected.D_rest (fun hd => hs.pos.not_ge (Profile.degree_mono hd))
    rw [binaryH_apply,he0,map_zero,LinearMap.zero_apply,map_zero,zero_mul,sub_zero]
    rfl

theorem carry_pair (hc : FiniteHopf A C) (hs : Selected A C x 2)
    {i : Op 2} (hi : i ∈ C) (a : Alg 2) :
    (carry hc hs).H (basis 2 i) a = simple (atOp x) (basis 2 i) a := by
  let z := Selected.D A x (basis 2 i)
  have hz := Selected.D_mem hc x (Selected.basic hi)
  have he : atOp x (A.mul z a) = eps 2 z * atOp x a + atOp x z * eps 2 a := by
    apply Cartan.agree ((atOp x).comp (A.mul.flip a))
      (((eps 2).smulRight (atOp x a)) + (atOp x).smulRight (eps 2 a)) z
    intro j hj
    change A.mul (basis 2 j) a x = eps 2 (basis 2 j) * a x + basis 2 j x * a (oneOp 2)
    by_cases e : j = oneOp 2
    · subst j
      have ne : x ≠ oneOp 2 := fun h => hs.pos.ne' (congrArg Sigma.fst h)
      rw [(A.unit _).1]
      simp [eps,basis,ne]
    rw [hs.primitive (hz j hj) e,eps_zero (Nat.pos_of_ne_zero fun h => e (op_zero Nat.prime_two j h)),
      zero_mul,zero_add,mul_comm]
  change binaryH A x (basis 2 i) a = basis 2 i x * atOp x a
  rw [binaryH_apply,he,add_sub_cancel_right,show eps 2 z = basis 2 i x from (counit A x _).1]

/-- In characteristic two a primitive for the iterated carry exists
already at exponent 2^u + 1. -/
theorem boundary (hc : FiniteHopf A C) (hs : Selected A C x 2)
    (hx : x.2.val = (List.replicate (2^k) u,[])) (hu : 0 < u) (hk : u ≤ k) :
    IsBoundary A C (2*(2^u+1)) (repeatPair (carry hc hs).H (2^u+1) (emptyForm 2)) := by
  obtain ⟨g,hg⟩ := nil_op hc hs hx hu hk
  have hz : ad (diff hc) (front C (atOp x)) = 0 := by
    have he := diff_zero hc (idx_cop hs hx hu k)
    rwa [Profile.op_ext _ x ((idx_val 2 k hu).trans hx.symm)] at he
  exact to_boundary hc (Nat.succ_pos _) hg hz (fun _ hi => carry_pair hc hs hi)

/-- Case 3 for the prime two, with no extra assumptions on M. -/
theorem conilpotent_two (hc : FiniteHopf A C) (hs : Selected A C x 2)
    (hx : x.2.val = (List.replicate (2^k) u,[])) (hu : 0 < u) (hk : u ≤ k)
    (h : Cyclic A (Exterior.rest C x) C x (2-1)) {M : Representation A} (R : Minimal M) :
    (cyclicExtension R h).Conilpotent := by
  have hfin : Finite (scalar A).I := inferInstanceAs (Finite Unit)
  obtain ⟨Q⟩ := resolutions 2 Nat.prime_two A (scalar A) hfin
  let T : Frames Q C := fun s => (frame_exists hc (Q.P s)).some
  have he := pull_periods T (carry hc hs) hc (fun _ hi => hi.1) hs.1 h (empty_closed A C)
    (n := 2^u+1) (by simpa using boundary hc hs hx hu hk) 0
  rw [pull_empty] at he
  exact unit_reduction hc (fun _ hi => hi.1) hs.1 h Q (scalarEquiv A)
    (fun i _ hi => scalar_trivial A i hi) he R

end Binary

def OddCarryNilpotent : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {A : Steenrod p} {C : Set (Op p)} {x : Op p} {u k : ℕ},
    p ≠ 2 → FiniteHopf A C → Selected A C x p → 0 < u → u ≤ k →
    x.2.val = (List.replicate (p^k) u,[]) →
    ∃ (D : Bar.Carry A (Exterior.rest C x) x (p-1)) (n : ℕ),
      Bar.IsBoundary A C (2*n) (Bar.repeatPair D.H n (Bar.emptyForm p))

theorem reduce_odd (ho : OddCarryNilpotent) : MargolisNilpotenceSpec.result := by
  apply Bar.bar_reduction
  intro p inst A C x u k hc hs hu hk hx
  by_cases he : p = 2
  · subst p
    exact ⟨Binary.carry hc hs,_,Binary.boundary hc hs hx hu hk⟩
  exact ho he hc hs hu hk hx

namespace Bar
open Selected Exterior Restriction
set_option maxHeartbeats 700000

/-- Reciprocal of the quantum factorial for the selected generator. -/
def scale (x : Op p) : ℕ → ZMod p
  | 0 => 1
  | n+1 => (coeff (sign x x) (n+1))⁻¹ * scale x n

def digit (A : Steenrod p) (x : Op p) (n : ℕ) : Func p :=
  scale x n • (eps p).comp (D A x ^ n)

theorem digit_apply (A : Steenrod p) (x : Op p) (n : ℕ) (v : Alg p) :
    digit A x n v = scale x n * eps p ((D A x ^ n) v) := rfl

theorem digit_zero (A : Steenrod p) (x : Op p) (v : Alg p) :
    digit A x 0 v = eps p v := by rw [digit_apply,scale,one_mul]; rfl

theorem digit_unit (hs : Selected A C x r) (n : ℕ) :
    digit A x n (basis p (oneOp p)) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [digit_zero,eps,basis]
  | succ n =>
    have h0 : D A x (basis p (oneOp p)) = 0 :=
      D_rest fun hd => hs.pos.not_ge (Profile.degree_mono hd)
    rw [digit_apply,pow_succ,Module.End.mul_apply,h0,map_zero,map_zero,mul_zero,ite_eq_right (by omega)]

theorem digit_step (hc : FiniteHopf A C) (hs : Selected A C x r) {m : ℕ} (hm : m+1 < r)
    (v : Alg p) : digit A x (m+1) (L A x v) = digit A x m v := by
  have cn := hs.numbers.2.2 (m+1) (by omega) hm
  rw [digit_apply,digit_apply,hs.DpowX hc,map_add,map_smul,map_smul,
    show eps p (L A x _) = 0 from L_zero hs.pos _,smul_zero,add_zero,smul_eq_mul,scale]
  rw [← mul_assoc,mul_right_comm _ _ (coeff _ _),inv_mul_cancel₀ cn,one_mul]

theorem digit_iter (hc : FiniteHopf A C) (hs : Selected A C x r) (n m : ℕ)
    (hm : m < r) (hn : n ≤ m) (v : Alg p) :
    digit A x m ((L A x ^ n) v) = digit A x (m-n) v := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [pow_succ',Module.End.mul_apply,digit_step hc hs hm,ih m (by omega) (by omega),
        Nat.succ_sub_succ_eq_sub]

theorem digit_eval (hc : FiniteHopf A C) (hs : Selected A C x r) (n m : ℕ) (hm : m < r) :
    digit A x m ((L A x ^ n) (basis p (oneOp p))) = if n = m then 1 else 0 := by
  by_cases h : n ≤ m
  · rw [digit_iter hc hs _ _ hm h,digit_unit hs]
    split_ifs <;> first | rfl | omega
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ n by omega)
    rw [ite_eq_right (by omega : n ≠ m),hj,add_assoc,pow_add,Module.End.mul_apply,
      digit_iter hc hs _ _ hm le_rfl,Nat.sub_self,digit_zero,add_comm 1 j,
      pow_succ',Module.End.mul_apply]
    exact L_zero hs.pos _

theorem digit_kill (hc : FiniteHopf A C) (hs : Selected A C x r) (n : ℕ) :
    P A (rest C x) ≤ ker (digit A x n) := by
  intro v hv
  have hm : (D A x ^ n) v ∈ P A (rest C x) := by
    induction n with
    | zero => exact hv
    | succ m ih => rw [pow_succ',Module.End.mul_apply]; exact hs.D_stable hc ih
  rw [LinearMap.mem_ker,digit_apply,show eps p _ = 0 from eps_pos A (rest C x) hm,mul_zero]

theorem digit_carry (hc : FiniteHopf A C) (hs : Selected A C x r) :
    ∃ d : Carry A (rest C x) x (r-1), d.G = digit A x (r-1) := by
  apply carry_with_top (Selected.quotient Fact.out hc hs).2.2.2 hs.pos _ (digit_kill hc hs _)
  intro z
  have := hs.numbers.1
  rw [digit_iter hc hs _ _ (by omega) le_rfl,Nat.sub_self,digit_zero]

/-- Dual spanning criterion for the cyclic quotient. -/
theorem quotient_ext (hc : FiniteHopf A C) (hs : Selected A C x r)
    {n : ℕ} (hn : n ≤ r) (f : Func p) (hf : P A (rest C x) ≤ ker f)
    (hp : ∀ i < n, f ((L A x ^ i) (basis p (oneOp p))) = 0)
    {v : Alg p} (hv : v ∈ space C) (hd : (D A x ^ n) v = 0) : f v = 0 := by
  induction n generalizing f v with
  | zero => change v = 0 at hd; rw [hd,map_zero]
  | succ n ih =>
    cases n with
    | zero =>
      let e := basis p (oneOp p)
      have he : D A x e = 0 := D_rest (fun hd => hs.pos.not_ge (Profile.degree_mono hd))
      rw [pow_one] at hd
      let w := v - v (oneOp p) • e
      have hw : w ∈ space C := (space C).sub_mem hv ((space C).smul_mem _ (basic hc.2.1))
      have hw₀ : w (oneOp p) = 0 := by simp [w,e,basis]
      have hwD : D A x w = 0 := by simp [w,he,hd]
      have hwP := kernel_mem hw hw₀ hwD (basis p (oneOp p))
      rw [(A.unit w).2] at hwP
      have hz : f w = 0 := hf hwP
      have fe : f e = 0 := hp 0 (by omega)
      simpa [w,map_sub,map_smul,fe] using hz
    | succ m =>
      let c := coeff (sign x x) (m+1)
      have cn : c ≠ 0 := hs.numbers.2.2 _ (by omega) (by omega)
      let w := c⁻¹ • L A x (D A x v)
      have hw : w ∈ space C := (space C).smul_mem _ (L_mem hc hs.1 (D_mem hc x hv))
      have hdn : (D A x ^ (m+1)) (D A x v) = 0 := by
        rw [← Module.End.mul_apply,← pow_succ,hd]
      have hr : (D A x ^ (m+1)) (v-w) = 0 := by
        unfold w
        rw [map_sub,map_smul,hs.DpowX hc,hdn,map_zero,smul_zero,add_zero,
          ← Module.End.mul_apply,← pow_succ,inv_smul_smul₀ cn,sub_self]
      have hz := ih (by omega) f hf (fun i hi => hp i (by omega)) ((space C).sub_mem hv hw) hr
      have hfw : f (L A x (D A x v)) = 0 := by
        apply ih (by omega) (f.comp (L A x)) _ _ (D_mem hc x hv) hdn
        · exact fun _ hy => hf (hs.L_stable hc hy)
        · intro i hi
          rw [LinearMap.comp_apply,← Module.End.mul_apply,← pow_succ']
          exact hp _ (by omega)
      simpa [w,map_sub,map_smul,hfw] using hz

def carryForm (A : Steenrod p) (x : Op p) (r : ℕ) : Pairing p :=
  ∑ i ∈ Finset.range (r-1), (digit A x (i+1)).smulRight (digit A x (r-1-i))

theorem carryForm_apply (A : Steenrod p) (x : Op p) (r : ℕ) (v a : Alg p) :
    carryForm A x r v a = ∑ i ∈ Finset.range (r-1),
      digit A x (i+1) v * digit A x (r-1-i) a := by
  simp only [carryForm,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
    smul_eq_mul]

theorem carryForm_eq (hc : FiniteHopf A C) (hs : Selected A C x r)
    (d : Carry A (rest C x) x (r-1)) (hg : d.G = digit A x (r-1))
    {j : Op p} (hj : j ∈ C) (a : Alg p) :
    carryForm A x r (basis p j) a = d.H (basis p j) a := by
  have hr := hs.numbers.1
  apply sub_eq_zero.mp
  apply quotient_ext hc hs le_rfl ((carryForm A x r).flip a - d.H.flip a)
    _ _ (basic hj) (hs.D_nil hj)
  · intro v hv
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.flip_apply,LinearMap.flip_apply,
      show d.H v = 0 from d.Hker hv,LinearMap.zero_apply,sub_zero,carryForm_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [show digit A x (i+1) v = 0 from digit_kill hc hs _ hv,zero_mul]
  · intro n hn
    rw [LinearMap.sub_apply,LinearMap.flip_apply,LinearMap.flip_apply,sub_eq_zero,carryForm_apply]
    cases n with
    | zero =>
      rw [pow_zero,Module.End.one_apply,d.norm,LinearMap.zero_apply]
      apply Finset.sum_eq_zero
      intro i _
      rw [digit_unit hs,ite_eq_right (by omega),zero_mul]
    | succ n =>
      rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))]
      · rw [digit_eval hc hs _ _ hn,ite_eq_left rfl,one_mul,pow_succ',Module.End.mul_apply,
          d.lower,hg,digit_eval hc hs _ _ (by omega),ite_eq_right (by omega),zero_mul,sub_zero]
        have mul (m : ℕ) : A.mul ((L A x ^ m) (basis p (oneOp p))) a = (L A x ^ m) a := by
          induction m with
          | zero => exact (A.unit a).1
          | succ m ih =>
            rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply]
            exact (A.assoc _ _ _).trans (congrArg (L A x) ih)
        rw [mul,digit_iter hc hs _ _ (by omega) (by omega)]
      · intro i hi ne
        rw [Finset.mem_range] at hi
        rw [digit_eval hc hs _ _ (by omega),ite_eq_right (by omega),zero_mul]

def OddFormula : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {A : Steenrod p} {C : Set (Op p)} {x : Op p} {u k : ℕ},
    p ≠ 2 → FiniteHopf A C → Selected A C x p → 0 < u → u ≤ k →
    x.2.val = (List.replicate (p^k) u,[]) →
    ∃ n, IsBoundary A C (2*n) (repeatPair (carryForm A x p) n (emptyForm p))

theorem explicit_reduction (ho : OddFormula) : MargolisNilpotenceSpec.result := by
  apply reduce_odd
  intro p inst A C x u k hp hc hs hu hk hx
  obtain ⟨n,hn,g,hg⟩ := ho hp hc hs hu hk hx
  obtain ⟨d,hd⟩ := digit_carry hc hs
  refine ⟨d,n,hn,g,?_⟩
  have he := replace_pair (C := C) (H := carryForm A x p) (J := d.H)
    (fun _ hi => carryForm_eq hc hs d hd hi) (s := 0) (f := emptyForm p) (g := emptyForm p)
    (fun _ _ _ => rfl) n
  rw [zero_add] at he
  intro w hw hm
  rw [hg w hw hm]
  cases w with
  | nil => rfl
  | cons i w =>
    rw [pre,pre,he w (by simpa using hw) (fun a ha => hm a (by simp [ha]))]

end Bar

namespace Bar
open Selected MilnorConvolution Resolution
set_option maxHeartbeats 650000

theorem digit_factorial (h2 : p ≠ 2) (hx : x.2.val = (List.replicate (p^k) u,[])) (m : ℕ) :
    scale x m = (m.factorial : ZMod p)⁻¹ := by
  have hd := x.2.property.2.2.2.2
  rw [hx] at hd
  simp [MilnorSpec.xiDeg,h2] at hd
  have ev : Even x.1 := by
    rw [← hd]
    exact Even.mul_left (even_two.mul_right _) _
  have hs : sign x x = 1 := (ev.mul_right _).neg_one_pow
  have he (i : ℕ) : coeff (1:ZMod p) i = i := by
    induction i with
    | zero => simp [coeff]
    | succ i ih => simp [coeff,ih,add_comm]
  induction m with
  | zero => simp [scale]
  | succ m ih =>
    rw [scale,hs,he,ih,Nat.factorial_succ,Nat.cast_mul,mul_inv_rev,mul_comm]

theorem digit_coordinate (A : Steenrod p) (h2 : p ≠ 2)
    (hx : x.2.val = (List.replicate (p^k) u,[])) {m : ℕ} {b : Op p}
    (hb : b.2.val = (List.replicate (p^k*m) u,[])) (z : Alg p) :
    digit A x m z = (m.factorial : ZMod p)⁻¹ * z b := by
  have hp : p.Prime := Fact.out
  let W (n : ℕ) := prod p (X p) (List.replicate (p^k*n) u)
  have repr {b : Op p} {n : ℕ} (h : b.2.val = (List.replicate (p^k*n) u,[])) :
      ev b = W n := by
    unfold ev test
    rw [h]
    exact right_unit _ (fun e => (h2 e).elim)
  have word (n : ℕ) (w : Word) (hw : valid p w) :
      eps p ((D A x ^ n) (A.word w)) = W n w := by
    induction n generalizing w with
    | zero =>
      change A.word w (oneOp p) = _
      rw [A.pairing _ hw]
      exact congrFun (repr (b := oneOp p) (n := 0) (by simp [oneOp])) w
    | succ n ih =>
      rw [pow_succ,Module.End.mul_apply]
      have ex : ev x = W 1 := repr (by simpa using hx)
      have he : Cartan.C p (ev x) (W n) = W (n+1) := by
        rw [ex]
        unfold W
        rw [cat_prod _ _ _ (fun e => (h2 e).elim),← List.replicate_add,
          Nat.mul_one,Nat.mul_succ,Nat.add_comm]
      exact (D_word A x ((eps p).comp (D A x ^ n)) (W n) ih w hw).trans (congrFun he w)
  rw [digit_apply,digit_factorial h2 hx]
  congr 1
  apply by_words A ((eps p).comp (D A x ^ m)) (Finsupp.lapply b) _ z
  intro w hw
  rw [LinearMap.comp_apply,word _ _ hw,Finsupp.lapply_apply,A.pairing _ hw]
  exact congrFun (repr hb).symm w

def Normal (f : Form p) := ∀ w, oneOp p ∈ w → f w = 0

theorem Normal.cut {f : Form p} (hf : Normal f) (i : Op p) : Normal (cut i f) :=
  fun w hw => hf (i::w) (by simp [hw])

theorem Normal.delta_unit {f : Form p} (hf : Normal f) (A : Steenrod p)
    (i : Op p) (w : List (Op p)) (hw : oneOp p ∈ i::w) :
    δ A f (i::w) = eps p (basis p i) * f w := by
  induction w generalizing i f with
  | nil => rw [δ]
  | cons j w ih =>
    rw [δ]
    by_cases hi : i = oneOp p
    · subst i
      have h0 : Bar.cut (oneOp p) f = 0 := by
        funext w
        exact hf (_::w) (by simp)
      have hz : δ A 0 (j::w) = 0 := by
        simpa using δ_smul (A := A) 0 (0 : Form p) (j::w)
      rw [h0,hz,sub_zero,(A.unit _).1,entry,lin_basis]
      simp [eps,basis]
    have hm : oneOp p ∈ j::w := (List.mem_cons.mp hw).resolve_left (Ne.symm hi)
    rw [ih (hf.cut i) j hm,hf _ hm,mul_zero]
    by_cases hj : j = oneOp p
    · subst j
      rw [(A.unit _).2,entry,lin_basis,show Bar.cut i f w = f (i::w) from rfl]
      simp [eps,basis]
    have hu := (List.mem_cons.mp hm).resolve_left (Ne.symm hj)
    have hz : entry f w = 0 := by
      apply LinearMap.ext; apply on_basis
      intro z
      rw [entry,lin_basis,hf _ (by simp [hu])]
      rfl
    rw [hz,LinearMap.zero_apply,show Bar.cut i f w = f (i::w) from rfl,
      hf _ (by simp [hu]),mul_zero,sub_zero]

theorem digit_aug (hs : Selected A C x r) (n : ℕ) (hn : 0 < n) :
    digit A x n (basis p (oneOp p)) = 0 := by
  rw [digit_unit hs,ite_eq_right hn.ne']

theorem carry_unit (hs : Selected A C x r) (z : Alg p) :
    carryForm A x r (basis p (oneOp p)) z = 0 ∧
      carryForm A x r z (basis p (oneOp p)) = 0 := by
  constructor
  · rw [carryForm_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [digit_aug hs _ (by omega),zero_mul]
  · rw [carryForm_apply]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [digit_aug hs _ (by omega),mul_zero]

theorem repeat_unit (hs : Selected A C x r) {f : Form p} {s : ℕ}
    (h : ∀ w : List (Op p), w.length = s → oneOp p ∈ w → f w = 0)
    (n : ℕ) (w : List (Op p)) (hw : w.length = s+2*n) (hu : oneOp p ∈ w) :
    repeatPair (carryForm A x r) n f w = 0 := by
  induction n generalizing f s with
  | zero => simp only [repeatPair]; exact h w (by simpa using hw) hu
  | succ n ih =>
    rw [repeatPair]
    apply ih (s := s+2) _ (by omega)
    intro v hv hm
    match v with
    | [] | [_] => simp at hv
    | i::j::v =>
      rw [pair]
      rcases List.mem_cons.mp hm with he | hm
      · subst i; rw [(carry_unit hs _).1,zero_mul]
      rcases List.mem_cons.mp hm with he | hm
      · subst j; rw [(carry_unit hs _).2,zero_mul]
      rw [h v (by simpa using hv) hm,mul_zero]

/-- Restricted to positive inputs the scalar coboundary is the negative
of δ. At a unit the two augmentation terms cancel. -/
theorem normalized_boundary (A : Steenrod p) {f g : Form p} {n : ℕ} (hn : 0 < n)
    (hf : ∀ w : List (Op p), w.length = n → oneOp p ∈ w → f w = 0) (hg : Normal g)
    (hd : ∀ w : List (Op p), w.length = n → (∀ i ∈ w, i ∈ C) → oneOp p ∉ w →
      -δ A g w = f w) : IsBoundary A C n f := by
  refine ⟨hn,g,?_⟩
  intro w hw hm
  match w with
  | [] => simp at hw
  | [_] => simp at hw; omega
  | i::j::w =>
    have hl : (j::w).length = n := by simpa using hw
    rw [δ_pre,pre,eps_mul,mul_assoc,← mul_sub]
    by_cases hu : oneOp p ∈ j::w
    · rw [hg.delta_unit A j w hu,hf _ hl hu,sub_self]
    · have hj : j ≠ oneOp p := fun e => hu (by simp [e])
      rw [eps_zero (Nat.pos_of_ne_zero (fun e => hj (op_zero Fact.out j e))),
        zero_mul,zero_sub,hd _ hl (fun a ha => hm a (by simp [ha])) hu]

def OddNormalized : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {A : Steenrod p} {C : Set (Op p)} {x : Op p} {u k : ℕ},
    p ≠ 2 → FiniteHopf A C → Selected A C x p → 0 < u → u ≤ k →
    x.2.val = (List.replicate (p^k) u,[]) →
    ∃ (n : ℕ) (g : Form p), 0 < n ∧ Normal g ∧
      ∀ w : List (Op p), w.length = 2*n → (∀ i ∈ w, i ∈ C) → oneOp p ∉ w →
        -δ A g w = repeatPair (carryForm A x p) n (emptyForm p) w

theorem normalized_reduction (ho : OddNormalized) : MargolisNilpotenceSpec.result := by
  apply explicit_reduction
  intro p inst A C x u k hp hc hs hu hk hx
  obtain ⟨n,g,hn,hg,hd⟩ := ho hp hc hs hu hk hx
  refine ⟨n,normalized_boundary A (by omega) ?_ hg hd⟩
  intro w hw hm
  exact repeat_unit hs (f := emptyForm p) (s := 0) (by simp) n w (by simpa) hm

namespace Tensor
open TensorAlgebra
open scoped TensorProduct
set_option maxHeartbeats 650000
variable {B : Type} [CommRing B] [Algebra (ZMod p) B]
local notation "K" => ZMod p
local notation "T" => TensorAlgebra K B
local notation "I" => (ι K (M := B))
variable (E : B →ₗ[ZMod p] Bar.Func p)

def front : B →ₗ[K] Module.End K (Form p) where
  toFun b := {
    toFun := pre (E b)
    map_add' := by intro f g; funext w; cases w <;> simp [pre,mul_add]
    map_smul' := by intro a f; funext w; cases w <;> simp [pre]; ring }
  map_add' a b := by
    apply LinearMap.ext; intro f; funext w; cases w <;> simp [pre,add_mul]
  map_smul' a b := by
    apply LinearMap.ext; intro f; funext w; cases w <;> simp [pre,mul_assoc]

/-- Tensors act by successive prefixes on scalar cochains. -/
def act : T →ₐ[K] Module.End K (Form p) := lift K (front E)

theorem act_letter (b : B) (f : Form p) : act E (I b) f = pre (E b) f := by
  rw [act,lift_ι_apply]; rfl

theorem act_pair (z : B ⊗[K] B) (f : Form p) (w : List (Op p)) :
    act E (CarryTensor.J p z) f w =
      match w with
      | i::j::v => MargolisCarryModelSpec.pairing (E.flip (basis p i))
          (E.flip (basis p j)) z * f v
      | _ => 0 := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add,map_add,LinearMap.add_apply,Pi.add_apply,ha,hb]
    match w with
    | [] | [_] => simp
    | _::_::_ => simp [add_mul]
  | tmul a b =>
    rw [CarryTensor.J_tmul,map_mul,Module.End.mul_apply,act_letter,act_letter]
    match w with
    | [] | [_] => simp [pre]
    | _::_::_ =>
      simp [pre,MargolisCarryModelSpec.pairing,mul_assoc]

def vacuum (p : ℕ) : Form p
  | [] => 1
  | _::_ => 0

def eval : T →ₗ[K] Form p := (LinearMap.applyₗ (vacuum p)).comp (act E).toLinearMap

theorem eval_mul (a v : T) : eval E (a*v) = act E a (eval E v) := by
  change act E (a*v) _ = _
  rw [map_mul]; rfl

theorem eval_pre (a : B) (v : T) : eval E (I a * v) = pre (E a) (eval E v) := by
  rw [eval_mul,act_letter]

theorem eval_one : eval E 1 = vacuum p := by
  change act E 1 _ = _
  rw [map_one]; rfl


theorem vacuum_zero (w : List (Op p)) :
    pre (eps p) (vacuum p) w - δ A (vacuum p) w = 0 := by
  match w with
  | [] | [_] => simp [pre,δ]
  | i::j::w =>
    have he : entry (vacuum p) w = 0 := by
      apply LinearMap.ext; apply on_basis
      intro a
      rw [entry,lin_basis]; rfl
    have hz : δ A (0 : Form p) (j::w) = 0 := by
      simpa using δ_smul (A := A) 0 (0 : Form p) (j::w)
    rw [pre,δ,he,show cut i (vacuum p) = 0 by rfl,hz]
    simp [vacuum]

/-- The augmentation terms at both ends match the two unit insertions.
The coproduct comparison is needed only on pairs from C. -/
theorem eval_diff (Δ : B →ₐ[K] B ⊗[K] B)
    (hunit : ∀ i ∈ C, E 1 (basis p i) = eps p (basis p i))
    (hpair : ∀ a, ∀ i ∈ C, ∀ j ∈ C, E a (A.mul (basis p i) (basis p j)) =
      MargolisCarryModelSpec.pairing (E.flip (basis p i)) (E.flip (basis p j)) (Δ a))
    (σ : T →ₐ[K] T) (d : Module.End K T)
    (hσ : ∀ a, σ (I a) = -I a)
    (hd : ∀ a, d (I a) = I 1 * I a - CarryTensor.J p (Δ a) + I a * I 1)
    (hm : ∀ v w, d (v*w) = d v*w + σ v*d w) (v : T) :
    ∀ w : List (Op p), (∀ i ∈ w, i ∈ C) →
      eval E (d v) w = pre (eps p) (eval E v) w - δ A (eval E v) w := by
  induction v using CarryTensor.word_ind with
  | one =>
    intro w _
    have h : d 1 = 0 := by simpa using (hm 1 1).symm
    rw [h,map_zero,Pi.zero_apply,eval_one,vacuum_zero]
  | add v t hv ht =>
    intro w hw
    rw [map_add,map_add,Pi.add_apply,hv _ hw,ht _ hw,map_add,delta_add]
    have add (f g : Form p) : pre (eps p) (f+g) w = pre (eps p) f w + pre (eps p) g w := by
      cases w <;> simp [pre,mul_add]
    rw [add]; abel
  | smul c v hv =>
    intro w hw
    rw [map_smul,map_smul,Pi.smul_apply,smul_eq_mul,hv _ hw,map_smul,δ_smul,mul_sub]
    cases w <;> simp [pre]; ring
  | pre a v hv =>
    intro w hw
    rw [hm,hσ,neg_mul,← sub_eq_add_neg,hd,add_mul,sub_mul,mul_assoc,mul_assoc,
      map_sub,map_add,map_sub,Pi.sub_apply,Pi.add_apply,Pi.sub_apply,eval_pre,eval_pre,
      eval_mul E (CarryTensor.J p _),act_pair,eval_pre,eval_pre,eval_pre]
    match w with
    | [] => simp [Bar.pre,δ]
    | [i] =>
      simp [Bar.pre,δ,hv [] (by simp)]
    | i::j::w =>
      have hi := hw i (by simp)
      have hj := hw j (by simp)
      have ht : ∀ a ∈ j::w, a ∈ C := fun a ha => hw a (by simp [ha])
      simp only [Bar.pre,δ_pre,hv _ ht,hunit i hi,hunit j hj,hpair a i hi j hj]
      ring

theorem act_carry (h2 : p ≠ 2) (hx : x.2.val = (List.replicate (p^k) u,[]))
    (X : B)
    (hcoord : ∀ m : ℕ, 1 ≤ m → m < p → ∃ b : Op p,
      b.2.val = (List.replicate (p^k*m) u,[]) ∧ ∀ j ∈ C, E (X^m) (basis p j) = basis p j b)
    (A : Steenrod p) (f : Form p) {i j : Op p} (hi : i ∈ C) (hj : j ∈ C) (w : List (Op p)) :
    act E (CarryTensor.carry p X) f (i::j::w) =
      carryForm A x p (basis p i) (basis p j) * f w := by
  rw [CarryTensor.carry,Finset.sum_Ico_eq_sum_range,map_sum,LinearMap.sum_apply,
    Finset.sum_apply,carryForm_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  obtain ⟨a,ha,ea⟩ := hcoord (m+1) (by omega) (by omega)
  obtain ⟨b,hb,eb⟩ := hcoord (p-1-m) (by omega) (by omega)
  rw [show 1+m = m+1 by omega,show p-(m+1) = p-1-m by omega,
    map_smul,map_mul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,Module.End.mul_apply,
    act_letter,act_letter,pre,pre,ea _ hi,eb _ hj,digit_coordinate A h2 hx ha,
    digit_coordinate A h2 hx hb,mul_inv_rev]
  ring

theorem eval_power (h2 : p ≠ 2) (hx : x.2.val = (List.replicate (p^k) u,[]))
    (X : B)
    (hcoord : ∀ m : ℕ, 1 ≤ m → m < p → ∃ b : Op p,
      b.2.val = (List.replicate (p^k*m) u,[]) ∧ ∀ j ∈ C, E (X^m) (basis p j) = basis p j b)
    (A : Steenrod p) (n : ℕ) :
    Agree C (2*n) (eval E (CarryTensor.carry p X ^ n))
      (repeatPair (carryForm A x p) n (emptyForm p)) := by
  have aux (n s : ℕ) (f g : Form p) (h : Agree C s f g) :
      Agree C (s+2*n) (act E (CarryTensor.carry p X ^ n) f)
        (repeatPair (carryForm A x p) n g) := by
    induction n generalizing s f g with
    | zero => simpa [repeatPair] using h
    | succ n ih =>
      rw [pow_succ,map_mul,Module.End.mul_apply,repeatPair,show s+2*(n+1) = s+2+2*n by omega]
      apply ih
      intro w hw hm
      match w with
      | [] | [_] => simp at hw
      | i::j::w =>
        rw [act_carry E h2 hx X hcoord A f (hm i (by simp)) (hm j (by simp)),pair,
          h w (by simpa using hw) (fun a ha => hm a (by simp [ha]))]
  have he := aux n 0 (vacuum p) (emptyForm p) (by
    intro w hw _
    rw [List.length_eq_zero_iff.mp hw]
    rfl)
  rw [zero_add] at he
  exact he

end Tensor

/-- Evaluate the exact tensor power on the finite stage, including units. -/
theorem odd_formula : OddFormula := by
  intro p inst A C x u k h2 hc hs hu hk hx
  obtain ⟨B,ringB,algB,Δ,y,z,E,co,nil,hy,hz,hunit,hpair,hcoord⟩ :=
    MargolisCarryModel.result h2 hc hs hu hk hx
  obtain ⟨σ,d,hσ,_,hd,hm,n,hn,g,hg⟩ := CarryTensor.result p h2 Δ co u hu y z nil hy hz
  have hdiff := Tensor.eval_diff E Δ hunit hpair σ d hσ hd hm g
  rw [hg] at hdiff
  have hpow := Tensor.eval_power E h2 hx (y^(p^u)) hcoord A n
  refine ⟨n,by omega,Tensor.eval E g,?_⟩
  intro w hw hall
  match w with
  | [] => simp at hw
  | [_] => simp at hw; omega
  | i::j::w =>
    have ht : ∀ a ∈ j::w, a ∈ C := fun a ha => hall a (by simp [ha])
    have hdw := hdiff (j::w) ht
    rw [pre,hpow (j::w) (by simpa using hw) ht] at hdw
    rw [δ_pre,pre,eps_mul,mul_assoc,← mul_sub,← hdw]

end Bar

theorem result : MargolisNilpotenceSpec.result := Bar.explicit_reduction Bar.odd_formula

/-- Specialization to the periodic extension constructed from the cyclic quotient. -/
theorem cyclic_conilpotent (hc : FiniteHopf A C) (hs : Selected A C x r)
    (hM : Finite M.I) {D : ℕ} (hD : 0 < D) (ht : Tests M D) (hd : r * x.1 < 2 * D)
    (R : Minimal M) (hu : 0 < u) (hk : u ≤ k)
    (hx : x.2.val = (List.replicate (p^k) u,[])) (hr : r = p)
    (h : Cyclic A (Exterior.rest C x) C x (r-1)) :
    (cyclicExtension R h).Conilpotent :=
  result Fact.out hc hs hM hD ht hd R hu hk hx hr h _ (canonical_ops R h).1 (canonical_ops R h).2

end IndexGeometry.TOP05.MargolisNilpotence
