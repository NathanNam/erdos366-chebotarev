import SK1687End
import SK1694Chart

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 980000
set_option maxRecDepth 15000
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1530 d sys p₀ pr cap Z C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))
variable {κ : ℝ}

theorem primary1706 (ht : t.length < G) (hκ : 0 < κ) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    let W := newer1694 d r.B r.t ⟨t.length,ht⟩ κ hκ
    ∀ (x : Fin q.p.A × Alphabet d) (m : Fin d.mesh.N)
      (l : L) (g : Gal(E/ℚ)) (J : Band),
      (l,g,J) ∈ now d q.p x.2 →
      J.lo ≤ (piece1567 d m).lo → (piece1567 d m).hi ≤ J.hi →
      ∃ U : Band, physical1576 d g q.p x.1 x.2 l U ∧
        Set.Icc ((W (j,m)).lo*κ) ((W (j,m)).hi*κ) ⊆ Set.Icc U.lo U.hi := by
  intro q W x m l g J mem lo hi
  let a := (⟨t.length,ht⟩ : Fin G)
  let s := letter1518 d ∘ word1509Wide d p₀ t q x
  let u := picks1509Wide d t j
  let c := Real.exp (r.t (site1512 r.B j a) + offset1518 d)
  have cp : 0 < c := Real.exp_pos _
  have slot : word1509Wide d p₀ t q x a = x.2 :=
    putHere1509 a (q.word x.1) x.2
  have pick : u a = j := by simp [u,a,picks1509Wide]
  have m0 : (l,g,J) ∈ now1512 d current (word1509Wide d p₀ t q x a) := by
    rw [slot]
    exact mem
  let R := entry1502 G c cp (l,g,J)
  have m1 : R ∈ (requested1510 r.B (s a) a (u a)).map (Erdos366.Phases.shift r.t) := by
    rw [pick]
    have perm := presentAt1512 d r.B (letter1518 d) r.t j current (offset1518 d)
      r.translated a (word1509Wide d p₀ t q x a)
    exact perm.mem_iff.mpr (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr m0,rfl⟩)
  have ins := installed1687 r.B s u a (.inl rfl) (t.length+1) (Nat.lt_succ_self _) ht
  have hr := List.map_subset (Erdos366.Phases.shift r.t) ins m1
  obtain ⟨U,hu,h₁,h₂⟩ := raw1687 d sys p₀ pr cap Z C shape current r t j ht x R hr
  refine ⟨U,hu,Set.Icc_subset_Icc ?_ ?_⟩
  · rw [←h₁]
    change c * J.lo ≤ c / κ * (piece1567 d m).lo * κ
    rw [mul_right_comm,div_mul_cancel₀ _ hκ.ne']
    exact mul_le_mul_of_nonneg_left lo cp.le
  · rw [←h₂]
    change c / κ * (piece1567 d m).hi * κ ≤ c * J.hi
    rw [mul_right_comm,div_mul_cancel₀ _ hκ.ne']
    exact mul_le_mul_of_nonneg_left hi cp.le

theorem covers1706 (ht : t.length < G) (hκ : 0 < κ)
    (hcur : ∀ {n₀ : ℕ} (p : Plan d n₀), p.current = current → currentBands d p) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    let W := newer1694 d r.B r.t ⟨t.length,ht⟩ κ hκ
    ∀ (g : Gal(E/ℚ)) (m : Fin d.mesh.N) (a : ℕ) (x : Fin q.p.A × Alphabet d),
      active185 d g (middle1567 d m) a x.2 →
      ∃ (w : L → ℕ) (U : L → Band),
        a ≤ Erdos366.CoordinateGate.total w r.tree ∧
        Erdos366.CoordinateGate.total w r.tree ≤ max 1 (Fintype.card L) ∧
        ∀ l, 0 < w l → physical1576 d g q.p x.1 x.2 l (U l) ∧
          Set.Icc ((W (j,m)).lo*κ) ((W (j,m)).hi*κ) ⊆ Set.Icc (U l).lo (U l).hi ∧ w l = 1 := by
  intro q W g m a x h
  let D := W (j,m)
  let Q := fun l (U : Band) => physical1576 d g q.p x.1 x.2 l U ∧
    Set.Icc (D.lo*κ) (D.hi*κ) ⊆ Set.Icc U.lo U.hi
  obtain ⟨w,lo,hi,hj⟩ := active1580 d q.p g m (hcur q.p rfl) x.2 a h
  have each (l : L) (hl : 0 < w l) : ∃ U, Q l U := by
    obtain ⟨J,hJ,hlo,hhi⟩ := hj l hl
    exact primary1706 d sys p₀ pr cap Z C shape current r t j ht hκ x m l g J hJ hlo hhi
  obtain ⟨U,h₁,h₂,h₃⟩ := setCover1582 w r.tree r.sep r.all Q a lo hi each
  refine ⟨w,U,h₁,h₂,?_⟩
  intro l hl
  obtain ⟨⟨p,s⟩,e⟩ := h₃ l hl
  exact ⟨p,s,e⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.primary1706
#print axioms Erdos366.Skeleton.Neutral.covers1706
