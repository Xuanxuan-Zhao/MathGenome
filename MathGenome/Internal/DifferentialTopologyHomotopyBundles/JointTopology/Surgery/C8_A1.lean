import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STubeShrink
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology

namespace JointTopology.Whitney
open SmoothManifolds ModelData TubeData Set
universe u v w z
variable {M : Type u} [TopologicalSpace M] {ι : Type v}

private theorem buffer [CompletelyNormalSpace M] {A O : Set M}
    (ha : IsLocallyClosed A) (ho : IsOpen O) (hs : A ⊆ O) :
    ∃ C : Set M, A ⊆ interior C ∧ C ⊆ O ∧ Disjoint C (closure A \ A) ∧
      closure C \ (closure A \ A) ⊆ C := by
  let K := Oᶜ \ closure A
  have sep : SeparatedNhds A K := by
    apply separatedNhds_iff_disjoint.mpr
    apply completely_normal
    · exact disjoint_left.mpr fun _ hx hk => hk.2 hx
    · have sub : closure K ⊆ Oᶜ := closure_minimal (fun _ h => h.1) ho.isClosed_compl
      exact disjoint_left.mpr fun _ hx hk => sub hk (hs hx)
  obtain ⟨U,W,hu,hw,au,kw,hd⟩ := sep
  refine ⟨closure U \ (closure A \ A), ?_, ?_, disjoint_sdiff_left, ?_⟩
  · exact (subset_inter au subset_coborder).trans (interior_maximal
      (inter_subset_inter subset_closure (Subset.refl _)) (hu.inter ha.isOpen_coborder))
  · intro x hx
    by_contra hn
    apply disjoint_left.mp (hd.closure_left hw) hx.1
    exact kw ⟨hn, fun hc => hx.2 ⟨hc, fun h => hn (hs h)⟩⟩
  · exact fun _ h => ⟨closure_minimal (fun _ hx => hx.1) isClosed_closure h.1, h.2⟩

variable {n : ℕ} {k : ModelKind} {S : Manifold n k M} {X : Set M}
  (D : Stratification S X ι)

private theorem miss {i j : ι} (hne : i ≠ j)
    (h : ¬ Incident X (D.piece i) (D.piece j)) :
    Disjoint (D.piece i).carrier (closure (D.piece j).carrier) := by
  apply disjoint_left.mpr
  intro x hi hj
  have hx : x ∈ X := D.cover ▸ (mem_iUnion.mpr ⟨i,hi⟩ :
    x ∈ ⋃ l, (D.piece l).carrier)
  exact h ⟨fun e => disjoint_left.mp (D.disjoint hne) hi (e ▸ hi), x, hi, hx, hj⟩

private theorem neighborhoods [Finite ι] [CompletelyNormalSpace M] :
    ∃ U : ι → Set M, (∀ i, IsOpen (U i)) ∧ (∀ i, (D.piece i).carrier ⊆ U i) ∧
      ∀ i j, i ≠ j → ¬ Incident X (D.piece i) (D.piece j) →
        Disjoint (U i) (D.piece j).carrier ∧
        (¬ Incident X (D.piece j) (D.piece i) → Disjoint (U i) (U j)) := by
  classical
  have pair (i j : ι) : ∃ L R : Set M, IsOpen L ∧ IsOpen R ∧
      (D.piece i).carrier ⊆ L ∧ (D.piece j).carrier ⊆ R ∧
      (i ≠ j → ¬ Incident X (D.piece i) (D.piece j) →
        Disjoint L (D.piece j).carrier ∧
        (¬ Incident X (D.piece j) (D.piece i) → Disjoint L R)) := by
    by_cases h : i ≠ j ∧ ¬ Incident X (D.piece i) (D.piece j)
    · have hd := miss D h.1 h.2
      by_cases e : Incident X (D.piece j) (D.piece i)
      · exact ⟨_,univ,isClosed_closure.isOpen_compl,isOpen_univ,
          fun _ hx hy => disjoint_left.mp hd hx hy,subset_univ _,
          fun _ _ => ⟨disjoint_left.mpr fun _ hx hy => hx (subset_closure hy),
            fun he => (he e).elim⟩⟩
      obtain ⟨L,R,hl,hr,il,jr,d⟩ := separatedNhds_iff_disjoint.mpr
        (completely_normal (miss D h.1.symm e).symm hd)
      exact ⟨L,R,hl,hr,il,jr,fun _ _ => ⟨d.mono_right jr, fun _ => d⟩⟩
    exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,
      fun hn he => (h ⟨hn,he⟩).elim⟩
  choose L R hl hr il jr d using pair
  let U := fun i => ⋂ j, L i j ∩ R j i
  refine ⟨U, fun i => isOpen_iInter_of_finite fun j => (hl i j).inter (hr j i),
    fun i => subset_iInter fun j => subset_inter (il i j) (jr j i), ?_⟩
  intro i j hn he
  have l : U i ⊆ L i j := fun _ hx => (mem_iInter.mp hx j).1
  have r : U j ⊆ R i j := fun _ hx => (mem_iInter.mp hx i).2
  exact ⟨(d i j hn he).1.mono_left l, fun h => ((d i j hn he).2 h).mono l r⟩

/-- First reserve a closed neighborhood for each center. For an upper center,
test against all lower reserves before taking its final closed neighborhood. -/
private theorem projectBuffers [Finite ι] [CompletelyNormalSpace M]
    (J : Set ι) (O : J → Set M) (ho : ∀ i, IsOpen (O i))
    (hs : ∀ i : J, (D.piece i).carrier ⊆ O i)
    (p : ∀ i, O i → M) (hp : ∀ i, Continuous (p i))
    (fixes : ∀ (i : J) (x : (D.piece i).carrier) (h : x.val ∈ O i),
      p i ⟨x.val,h⟩ = x.val) :
    ∃ C : J → Set M,
      (∀ i : J, (D.piece i).carrier ⊆ interior (C i) ∧ C i ⊆ O i ∧
        Disjoint (C i) (closure (D.piece i).carrier \ (D.piece i).carrier) ∧
        closure (C i) \ (closure (D.piece i).carrier \ (D.piece i).carrier) ⊆ C i) ∧
      ∀ i j : J, Incident X (D.piece i) (D.piece j) →
        ∀ y : O j, y.val ∈ C i ∩ C j → p j y ∈ O i := by
  classical
  choose R hr sr _ cr using fun i : J => buffer (D.piece i).locallyClosed (ho i) (hs i)
  let W := fun (j i : J) => (closure (R i))ᶜ ∪ Subtype.val '' (p j ⁻¹' O i)
  have hw (j i : J) : IsOpen (W j i) := isClosed_closure.isOpen_compl.union
    ((ho j).isOpenMap_subtype_val _ ((ho i).preimage (hp j)))
  let lower := fun j : J => {i : J // Incident X (D.piece i) (D.piece j)}
  let V := fun j : J => interior (R j) ∩ ⋂ i : lower j, W j i.val
  have hv (j : J) : IsOpen (V j) :=
    isOpen_interior.inter (isOpen_iInter_of_finite fun i => hw j i.val)
  have sv (j : J) : (D.piece j).carrier ⊆ V j := by
    refine subset_inter (hr j) (subset_iInter ?_)
    rintro ⟨i,hij⟩ x hx
    by_cases h : x ∈ closure (R i)
    · right
      have ne : j.val ≠ i.val := fun e => hij.1 (congrArg (fun a => (D.piece a).carrier) e.symm)
      have rev : ¬ Incident X (D.piece j) (D.piece i) :=
        fun hji => lt_asymm (D.frontier _ _ hij).2 (D.frontier _ _ hji).2
      have xi := sr i (cr i ⟨h, fun hf => disjoint_left.mp (miss D ne rev) hx hf.1⟩)
      refine ⟨⟨x,hs j hx⟩,?_,rfl⟩
      change p j ⟨x,hs j hx⟩ ∈ O i
      rw [fixes j ⟨x,hx⟩]
      exact xi
    exact Or.inl h
  choose C hc sc dc cc using fun i : J => buffer (D.piece i).locallyClosed (hv i) (sv i)
  have sub (i : J) : C i ⊆ R i := fun _ h => interior_subset (sc i h).1
  refine ⟨C,fun i => ⟨hc i,(sub i).trans (sr i),dc i,cc i⟩,?_⟩
  intro i j hij y hy
  rcases mem_iInter.mp (sc j hy.2).2 (⟨i,hij⟩ : lower j) with h|⟨z,hz,e⟩
  · exact (h (subset_closure (sub i hy.1))).elim
  · have eq : z = y := Subtype.ext e
    exact eq ▸ (show p j z ∈ O i from hz)

/-- Buffers for a finite family of stratum tubes (TOP02-8-A1). -/
theorem tubeBuffers : tubeBuffersSpec.{u,v,w,z} := by
  classical
  intro n k M _ S X ι _ D _ J r I E _ _ _ B g t V hv av
  let := SmoothManifolds.TopologicalManifold.regularSpace S.topologicalManifold
  let := S.topologicalManifold.secondCountable
  obtain ⟨U,hu,au,sep⟩ := neighborhoods D
  choose q _ sub old same using fun i : J =>
    STubeShrink.tubeShrink (t i) (V i ∩ U i) ((hv i).inter (hu i))
      (by rintro _ ⟨x,rfl⟩; exact ⟨av i x.property, au i x.property⟩)
  have inc (i : J) : (q i).domain ⊆ U i := fun _ h => (sub i h).2
  let p := fun (i : J) (y : (q i).domain) => ((q i).pi y).val
  have pc (i : J) : Continuous (p i) :=
    continuous_subtype_val.comp ((STubeShrink.projCont (B i)).comp
      (continuous_subtype_val.comp (q i).chart.symm.continuous))
  have center (i : J) : (D.piece i).carrier ⊆ (q i).domain :=
    fun x h => (STube.containsCenter (q i)).1 ⟨⟨x,h⟩,rfl⟩
  obtain ⟨C,hc,hp⟩ := projectBuffers D J (fun i => (q i).domain)
    (fun i => (q i).open_domain) center p pc
    (fun i x h => congrArg Subtype.val ((STube.containsCenter (q i)).2 x h).1)
  refine ⟨q,C,?_,?_,hp⟩
  · intro i
    obtain ⟨a,b,c,d⟩ := hc i
    exact ⟨fun _ h => (sub i h).1,old i,same i,a,b,c,d,
      fun j hn he => (sep i j hn he).1.mono_left (inc i)⟩
  · intro i j hn he hf
    have hd := ((sep i j (fun e => hn (Subtype.ext e)) he).2 hf).mono (inc i) (inc j)
    exact ⟨hd,hd.mono (hc i).2.1 (hc j).2.1⟩

end JointTopology.Whitney
